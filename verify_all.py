#!/usr/bin/env python3
"""Independent exact rational (`fractions.Fraction`) verification of all algebraic
and dynamical theorems in `SuperspreadingRenewalLag.lean`.

Runs 10,000 deterministic-seed randomized `Fraction` trials plus exact checks of all
five concrete `RatQ` pathogen and surveillance-lag witnesses.
"""

import random
from fractions import Fraction


def nbVariance(R0: Fraction, k: Fraction) -> Fraction:
    return R0 * (1 + R0 / k)


def extFactorKHalf(R0: Fraction, q: Fraction) -> Fraction:
    return 1 + q - 2 * R0 * q * q


def extFactorK2(R0: Fraction, q: Fraction) -> Fraction:
    u = R0 / 2
    return u * u * q * q - (u * u + 2 * u) * q + 1


def meanContact(theta: Fraction, m: Fraction) -> Fraction:
    return (1 - theta) + theta * m


def secondMoment(theta: Fraction, m: Fraction) -> Fraction:
    return (1 - theta) + theta * m * m


def cvSqTwoStratum(theta: Fraction, m: Fraction) -> Fraction:
    mc = meanContact(theta, m)
    return secondMoment(theta, m) / (mc * mc) - 1


def uniformControlR(theta: Fraction, m: Fraction, u: Fraction) -> Fraction:
    return (1 - u) * secondMoment(theta, m) / meanContact(theta, m)


def targetedControlR(theta: Fraction, m: Fraction, u: Fraction) -> Fraction:
    mc = meanContact(theta, m)
    m_prime = m - u * mc / theta
    return ((1 - theta) + theta * m_prime * m_prime) / ((1 - u) * mc)


def wallingaR0(x: Fraction, a: int) -> Fraction:
    return (1 + x / a) ** a


def wallingaHIT(x: Fraction, a: int) -> Fraction:
    return 1 - 1 / wallingaR0(x, a)


def verify_randomized(n_trials: int = 10_000) -> None:
    rng = random.Random(20261223)
    for _ in range(n_trials):
        # 1. Exact extinction polynomial factorizations + variance paradox
        R0 = Fraction(rng.randint(11, 120), 10)
        q = Fraction(rng.randint(1, 99), 100)
        assert q * q * (1 + 2 * R0 * (1 - q)) - 1 == (q - 1) * extFactorKHalf(R0, q)
        assert q * (1 + R0 * (1 - q)) - 1 == (q - 1) * (1 - R0 * q)
        assert q * (1 + (R0 / 2) * (1 - q)) ** 2 - 1 == (q - 1) * extFactorK2(R0, q)
        k1 = Fraction(rng.randint(1, 50), 10)
        k2 = k1 + Fraction(rng.randint(1, 50), 10)
        assert nbVariance(R0, k2) < nbVariance(R0, k1)
        # 2. Two-stratum spectral amplification & targeted control dominance
        theta = Fraction(rng.randint(5, 45), 100)
        m = Fraction(rng.randint(20, 120), 10)
        mc = meanContact(theta, m)
        assert secondMoment(theta, m) - mc * mc == theta * (1 - theta) * (m - 1) ** 2
        assert cvSqTwoStratum(theta, m) > 0
        # Choose feasible budget u so m' >= 1
        max_u = theta * (m - 1) / mc
        u = max_u * Fraction(rng.randint(1, 9), 10)
        if 0 < u < 1:
            assert targetedControlR(theta, m, u) < uniformControlR(theta, m, u)
        # 3. Wallinga-Lipsitch strict monotonicity for a = 1..6 + exact gap a=2 vs a=1
        x = Fraction(rng.randint(1, 40), 10)
        for a in range(1, 6):
            assert wallingaR0(x, a) < wallingaR0(x, a + 1)
            assert wallingaHIT(x, a) < wallingaHIT(x, a + 1)
        assert wallingaR0(x, 2) - wallingaR0(x, 1) == x * x / 4
        # 4. Surveillance convolution lag & false-alarm persistence
        w0 = Fraction(rng.randint(1, 9), 10)
        w1 = 1 - w0
        rho = Fraction(rng.randint(11, 25), 10)
        I_cur = Fraction(rng.randint(10, 500), 1)
        assert w0 * I_cur + w1 * (I_cur / rho) < I_cur
        R_low = Fraction(rng.randint(4, 9), 10)
        R_high = R_low + Fraction(rng.randint(2, 15), 10)
        Y_t = w0 * (R_high * I_cur) + w1 * I_cur
        Y_next = w0 * (R_low * R_high * I_cur) + w1 * (R_high * I_cur)
        assert R_low < Y_next / Y_t


def verify_witnesses() -> None:
    # Witness 1: SARS-CoV-1 (R0 = 3, k = 1/2 vs k = 1)
    R0 = Fraction(3, 1)
    assert extFactorKHalf(R0, Fraction(1, 2)) == 0
    assert Fraction(1, 3) < Fraction(1, 2)
    assert nbVariance(R0, Fraction(1, 1)) == 12
    assert nbVariance(R0, Fraction(1, 2)) == 21
    # Witness 2: k = 2 root bracket at R0 = 3
    assert extFactorK2(R0, Fraction(1, 5)) > 0
    assert extFactorK2(R0, Fraction(1, 4)) < 0
    # Witness 3: Wallinga-Lipsitch US Spring 2020 (x = 3/2)
    x = Fraction(3, 2)
    assert wallingaR0(x, 1) == Fraction(5, 2)
    assert wallingaR0(x, 2) == Fraction(49, 16)
    assert wallingaR0(x, 3) == Fraction(27, 8)
    assert wallingaHIT(x, 1) == Fraction(3, 5)
    assert wallingaHIT(x, 3) == Fraction(19, 27)
    # Witness 4: Two-stratum superspreader theta = 1/5, m = 9, u = 1/10
    assert cvSqTwoStratum(Fraction(1, 5), Fraction(9, 1)) == Fraction(256, 169)
    assert targetedControlR(Fraction(1, 5), Fraction(9, 1), Fraction(1, 10)) < uniformControlR(
        Fraction(1, 5), Fraction(9, 1), Fraction(1, 10)
    )
    # Witness 5: 14-day lead-time multiplier at rho = 6/5
    assert Fraction(6, 5) ** 14 > 12


if __name__ == "__main__":
    verify_randomized(10_000)
    verify_witnesses()
    print("ALL 10,000 RANDOMIZED FRACTION TRIALS + 5 RATQ WITNESSES PASSED.")
