use dates::{date_from_day, day_from_date, Date};

fn date(year: i32, month: i32, day: i32) -> Date {
    Date { year, month, day }
}

#[test]
fn the_first_and_the_last_day() {
    assert_eq!(date_from_day(0), date(2000, 1, 1));
    assert_eq!(date_from_day(36524), date(2099, 12, 31));
}

#[test]
fn new_year() {
    assert_eq!(date_from_day(2921), date(2007, 12, 31));
    assert_eq!(date_from_day(2922), date(2008, 1, 1));
    assert_eq!(date_from_day(3288), date(2009, 1, 1));
}

#[test]
fn end_of_february() {
    assert_eq!(date_from_day(2980), date(2008, 2, 28));
    assert_eq!(date_from_day(2981), date(2008, 2, 29));
    assert_eq!(date_from_day(2982), date(2008, 3, 1));
    assert_eq!(date_from_day(3347), date(2009, 3, 1));
}

/// Found by Kani: these came out as day 0 of January in the next year.
#[test]
fn last_day_of_a_leap_year() {
    assert_eq!(date_from_day(365), date(2000, 12, 31));
    assert_eq!(date_from_day(366), date(2001, 1, 1));
    assert_eq!(date_from_day(9131), date(2024, 12, 31));
}

/// Walks through a calendar of its own, day by day, and compares every date.
#[test]
fn every_day_from_2000_to_2099() {
    let mut number = 0;
    let mut wrong = Vec::new();
    for year in 2000..=2099 {
        let leap = (year % 4 == 0 && year % 100 != 0) || year % 400 == 0;
        let february = if leap { 29 } else { 28 };
        let lengths = [31, february, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
        for (month, length) in (1..).zip(lengths) {
            for day in 1..=length {
                let right = date(year, month, day);
                assert_eq!(day_from_date(right), number);
                if date_from_day(number) != right {
                    wrong.push((number, date_from_day(number), right));
                }
                number += 1;
            }
        }
    }
    assert_eq!(number, 36525);
    assert!(wrong.is_empty(), "{} wrong (number, got, right): {:?}", wrong.len(), wrong);
}

#[test]
fn there_and_back() {
    for number in 0..=36524 {
        assert_eq!(day_from_date(date_from_day(number)), number);
    }
}
