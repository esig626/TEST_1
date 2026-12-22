"""Independent integer checks after clearing the denominators in D2-02."""
tests = {
    "all-A and success": 8 * 9 == 3 * 24 and 9 * 8 < 25 * 3,
    "private mass": 3 * 9 + 1 == 28 and 28 * 9**4 < 25**4 and 24 < 28,
    "slope and total": 2 * 4 < 9 and 9 * 3 - 2 == 25,
    "tail bound": 10 * 8**24 < 9**24,
    "Taylor": 9 * 2 * 5 == 3 * 10 * 3 and 50 + 30 + 9 == 89,
    "power loss": 15 * 24 * (9 + 16) == 9000,
    "strict gap": 50 * 75 < 89 * (48 - 5) and 640 + 1 < 1000,
    "small orders": 25 * 3**4 < 16 * 4**4 and 2000 < 3 * (720 - 1),
    "vertex": 9 * 2000 < 25 * 1250 and 9 * 2 * 1250 == 25 * 9 * 100,
    "requested accuracy": 1 + 2 < 4,
}
for name, ok in tests.items():
    if not ok:
        raise ArithmeticError(name)
    print("PASS", name)
