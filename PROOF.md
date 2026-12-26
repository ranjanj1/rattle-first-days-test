# Proof for `src/lib.rs`

## 1. The piece

`date_from_day` and `day_from_date`, which belong together, with the two helpers they call
(`days_in_month`, `is_leap_year`). They are small, only use whole numbers, and have a fixed range.
Before any change, all 4 existing tests passed.

## 2. The promise

> Day 0 is 1 January 2000, each following number up to 36524 gives the next calendar day, and every
> date gives its number back.

Details:

- "The next calendar day" is the day after in the same month; after the last day of a month, the 1st of
  the next month; after 31 December, 1 January of the next year.
- Months have 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31 days. February has 29 in leap years:
  years divisible by 4, but not those divisible by 100, unless divisible by 400.
- Day 36524 is 31 December 2099.
- "Every date" means every real date from 1 January 2000 to 31 December 2099.
- The proof has its own month table and leap year rule. It does not use those in the code.
- Left out: numbers below 0 or above 36524, and dates that do not exist or are outside those years.
  The README gives no meaning to them.

## 3. The tool

Kani 0.69.0 (CBMC 6.11.0), because the range is fixed. There are also only 36525 inputs, so a normal
test tries them all as a second look.

## 4. What happened

Kani refused the original code: "not a real date", for day 365. The code gave year 2001, month 1,
day 0. Right is 31 December 2000. The normal test that tries every day found 25 wrong days: 31 December
of every leap year from 2000 to 2096, and no others.

The old test `there_and_back` did not see it, because `day_from_date` turns "0 January 2001" back
into 365.

The cause: the first year of each four has 366 days, numbered 0 to 365, but the code stopped at 364.
The repair:

```diff
-    let (years, mut left) = if rest < 365 {
+    let (years, mut left) = if rest < 366 {
```

With the same promise and the same proof, Kani accepts the repaired code. The three proofs are at the
end of `src/lib.rs`. The bad input is now the test `last_day_of_a_leap_year`.

## 5. Can the proof fail?

- Planted bug, `(years + 3) / 4` changed to `(years + 4) / 4`: refused, "not the same date" and
  "not the same number".
- Lazy version, always 1 January 2000 and always number 0: refused, "last day is wrong",
  "not the same date" and "not the same number".

Afterwards the code was put back. Its checksum (`shasum src/lib.rs`) is the same as before:
`47033d11a6f11a49c6eb01c33a90e84ad7bcb979`.

## 6. Report

```
Promise:        Day 0 is 1 January 2000, each following number up to 36524 gives the next calendar
                day, and every date gives its number back.
Result:         the code broke the promise, repaired, then proved
Proved:         for all day numbers 0 to 36524 and all real dates from 2000 to 2099. For these, also
                no crash, no overflow, and every loop ends
Tested only:    nothing extra. All 6 normal tests pass; one tries all 36525 days
Not covered:    numbers below 0 or above 36524, dates that do not exist (day_from_date accepts them
                without complaint), years outside 2000 to 2099 (is_leap_year is wrong for 2100),
                and whether the chip counts correctly
Can it fail:    planted bug: refused with "not the same date" /
                lazy version: refused with "last day is wrong"
Trusted:        Kani 0.69.0 with CBMC 6.11.0, the Rust compiler, and that the promise says what you want
Code changed:   one number, `rest < 365` to `rest < 366` in date_from_day
Run it again:   cargo kani --output-format terse   (about 15 seconds)
```
