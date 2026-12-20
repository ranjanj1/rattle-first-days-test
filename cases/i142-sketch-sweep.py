# Source: https://github.com/anthropics/rattle/issues/142
# Reported: 11,000 -> 12,100 steps returns SAME, expected DIFFERS (an exact 10% increase);
# 12,101 returns DIFFERS. Run from the root of the rattle checkout:  python3 THIS_FILE
import sys
sys.path.insert(0, "antt/tools/sketch-sweep")
import sweep

def report(steps):
    # fake adds 10 kernel steps
    return sweep.fake(f=("has-holes", ["T"], [], [], steps - 10))

for steps in (12099, 12100, 12101):
    score = sweep.Score()
    score.add("test", report(11000), report(steps), [])
    print(steps, score.word())
