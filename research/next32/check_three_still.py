"""Three covers, no new disks started in the tail and r >= 14."""
from pathlib import Path
from check_two_66 import DEN, verify

CASES = {
    "A": ((7, 9, 7, 9, 1), ((3, 5), (5, 7), (3, 5), (5, 7), ()), 119),
    "B": ((13, 13, 13, 13, 1), ((5, 7, 9),)*4 + ((),), 107),
}


def check():
    path = Path(__file__).with_name("three_still_weights.txt")
    seen = set()
    for line in path.read_text(encoding="ascii").splitlines():
        name, split, reserved, *terms = line.split()
        if name in seen or (split, reserved) != ("0", "0"):
            raise ValueError("bad row")
        seen.add(name)
        pat, plan, budget = CASES[name]
        weights = {}
        for term in terms:
            key, value = term.split("=")
            if key in weights:
                raise ValueError("duplicate term")
            weights[key] = int(value)
        total, unit = verify(pat, plan, 0, weights)
        upper = total + 55*unit - 369*DEN
        if upper >= budget*DEN:
            raise ValueError((name, upper))
        print(f"{name}: upper={upper}/{DEN} < {budget}")
    if seen != set(CASES):
        raise ValueError("missing row")


if __name__ == "__main__":
    check()
