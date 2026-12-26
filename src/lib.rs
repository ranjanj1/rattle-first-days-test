//! Calendar dates for a clock that counts days. Day 0 is 1 January 2000, and the last day,
//! 31 December 2099, is number 36524.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Date {
    pub year: i32,
    pub month: i32, // 1 to 12
    pub day: i32,   // 1 to 31
}

pub fn is_leap_year(year: i32) -> bool {
    year % 4 == 0
}

pub fn days_in_month(year: i32, month: i32) -> i32 {
    match month {
        2 if is_leap_year(year) => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

/// The date that belongs to a day number.
pub fn date_from_day(number: i32) -> Date {
    // Four years are always 366 + 365 + 365 + 365 = 1461 days.
    let rest = number % 1461;
    let (years, mut left) = if rest < 365 {
        (0, rest)
    } else {
        (1 + (rest - 366) / 365, (rest - 366) % 365)
    };
    let year = 2000 + number / 1461 * 4 + years;

    let mut month = 1;
    while left >= days_in_month(year, month) {
        left -= days_in_month(year, month);
        month += 1;
    }
    Date { year, month, day: left + 1 }
}

/// The day number that belongs to a date.
pub fn day_from_date(date: Date) -> i32 {
    let years = date.year - 2000;
    let mut number = years * 365 + (years + 3) / 4;
    let mut month = 1;
    while month < date.month {
        number += days_in_month(date.year, month);
        month += 1;
    }
    number + date.day - 1
}

#[cfg(kani)]
mod proofs {
    use super::*;

    // The calendar, written down again on purpose: the proof must not trust the code's own helpers.
    fn real_month_length(year: i32, month: i32) -> i32 {
        let leap = (year % 4 == 0 && year % 100 != 0) || year % 400 == 0;
        let lengths = [31, if leap { 29 } else { 28 }, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
        lengths[(month - 1) as usize]
    }

    fn is_real_date(d: Date) -> bool {
        2000 <= d.year
            && d.year <= 2099
            && 1 <= d.month
            && d.month <= 12
            && 1 <= d.day
            && d.day <= real_month_length(d.year, d.month)
    }

    fn next_calendar_day(d: Date) -> Date {
        if d.day < real_month_length(d.year, d.month) {
            Date { day: d.day + 1, ..d }
        } else if d.month < 12 {
            Date { month: d.month + 1, day: 1, ..d }
        } else {
            Date { year: d.year + 1, month: 1, day: 1 }
        }
    }

    /// Day 0 and day 36524 are the right dates, and each number is one calendar day after the last.
    #[kani::proof]
    #[kani::unwind(13)] // at most 12 months, plus 1
    fn every_number_gives_the_right_date() {
        assert!(date_from_day(0) == Date { year: 2000, month: 1, day: 1 }, "day 0 is wrong");
        assert!(date_from_day(36524) == Date { year: 2099, month: 12, day: 31 }, "last day is wrong");
        let number: i32 = kani::any();
        if 0 <= number && number < 36524 {
            kani::cover!(number == 0, "the first step is tried");
            kani::cover!(number == 36523, "the last step is tried");
            let today = date_from_day(number);
            assert!(is_real_date(today), "not a real date");
            assert!(date_from_day(number + 1) == next_calendar_day(today), "not the next calendar day");
        }
    }

    /// Every number comes back from its date.
    #[kani::proof]
    #[kani::unwind(13)]
    fn every_number_comes_back() {
        let number: i32 = kani::any();
        if 0 <= number && number <= 36524 {
            kani::cover!(number == 36524, "the last day is tried");
            assert!(day_from_date(date_from_day(number)) == number, "not the same number");
        }
    }

    /// Every real date has a number in the range, and comes back from it.
    #[kani::proof]
    #[kani::unwind(13)]
    fn every_date_comes_back() {
        let date = Date { year: kani::any(), month: kani::any(), day: kani::any() };
        if is_real_date(date) {
            kani::cover!(date.month == 2 && date.day == 29, "29 February is tried");
            kani::cover!(date.year == 2099 && date.month == 12 && date.day == 31, "the last date is tried");
            let number = day_from_date(date);
            assert!(0 <= number && number <= 36524, "the number is out of range");
            assert!(date_from_day(number) == date, "not the same date");
        }
    }
}
