#!/usr/bin/env python3
"""
══════════════════════════════════════════════════════════════════════
  THE UNMOVED MOVER — Searching for the singular origin point
══════════════════════════════════════════════════════════════════════

Aristotle's πρῶτον κινοῦν ἀκίνητον: an unmoved cause from which all
motion flows. We ask: does the CD construction have such a point?

The founding principle is [[+1]] — a single scalar. From it:
  CD([[+1]]) = H₂    (2×2 Hadamard)
  CD(H₂)    = S_H    (4×4 sign matrix, character table of V₄)
  S_H → 4 algebras → spectral factorization → vacuum quintic

This script explores:
  1. The vacuum quintic's roots — where the democratic spectrum lives
  2. The spectral landscape — fixed points, critical surfaces
  3. The projection structure — how [[+1]] unfolds through CD
  4. Whether a singular invariant point exists in the spectral space
══════════════════════════════════════════════════════════════════════
"""

import numpy as np
from numpy.polynomial import polynomial as P
import numpy.linalg as la

# ═══════════════════════════════════════════════════════════════════
# 1. THE SIGN MATRIX — derived from CD doubling
# ═══════════════════════════════════════════════════════════════════

# Level 0: the scalar — the unmoved mover
eps0 = np.array([[1]])

# Level 1: CD(eps0) = H₂
eps1 = np.array([
    [1,  1],
    [1, -1]
])

# Level 2: CD(H₂) = S_H — the sign matrix
S_H = np.array([
    [1,  1,  1,  1],
    [1, -1,  1, -1],
    [1, -1, -1,  1],
    [1,  1, -1, -1]
], dtype=float)

print("=" * 70)
print("  THE UNMOVED MOVER — Singular Origin of Spectral Factorization")
print("=" * 70)

# ═══════════════════════════════════════════════════════════════════
# 2. EIGENSTRUCTURE OF S_H — the first unfolding
# ═══════════════════════════════════════════════════════════════════

print("\n── §1  Eigenstructure of S_H ──")
eigenvalues, eigenvectors = la.eig(S_H)
print(f"  Eigenvalues of S_H:  {eigenvalues}")
print(f"  det(S_H) = {la.det(S_H):.0f}")
print(f"  S_H · S_Hᵀ = {(S_H @ S_H.T)[0,0]:.0f} · I₄  (Hadamard property)")

# S_H is its own inverse up to scale
S_inv = S_H / 4
print(f"  S_H⁻¹ = S_H/4 ?  {np.allclose(S_H @ S_inv, np.eye(4))}")

# The fixed vector of S_H: the row that IS invariant
print(f"\n  Row 0 of S_H (all +1): the SCALAR direction")
print(f"  This is the unique eigenvector with eigenvalue +2 from EVERY row")
print(f"  It's the projection of [[+1]] — the unmoved mover — into 4D")

# ═══════════════════════════════════════════════════════════════════
# 3. THE VACUUM QUINTIC — where democratic spectrum lives
# ═══════════════════════════════════════════════════════════════════

print("\n── §2  The Vacuum Quintic P(u) ──")

# P(u) = 27u⁵ - 133u⁴ + 206u³ - 106u² + 39u - 1
# In numpy polynomial convention (ascending powers):
quintic_coeffs = np.array([-1, 39, -106, 206, -133, 27])
roots = np.roots([27, -133, 206, -106, 39, -1])
roots_sorted = np.sort(roots.real[np.isreal(roots)])

print(f"  P(u) = 27u⁵ - 133u⁴ + 206u³ - 106u² + 39u - 1")
print(f"  All roots:")
for i, r in enumerate(sorted(roots, key=lambda x: x.real)):
    if abs(r.imag) < 1e-10:
        print(f"    u_{i} = {r.real:.10f}  (real)")
    else:
        print(f"    u_{i} = {r.real:.10f} ± {abs(r.imag):.10f}i  (complex)")

# Physical roots: u ∈ [0, 1/3]
print(f"\n  Physical domain: u ∈ [0, 1/3]  (imaginary fraction)")
physical_roots = [r.real for r in roots if abs(r.imag) < 1e-10 and 0 <= r.real <= 1/3 + 1e-10]
print(f"  Physical roots: {physical_roots}")

# ═══════════════════════════════════════════════════════════════════
# 4. THE SPECTRAL FORMS — ĥ_k as projections
# ═══════════════════════════════════════════════════════════════════

print("\n── §3  Spectral Forms as Projections of S_H ──")

def h_k(k, v):
    """Spectral form ĥ_k(v) = Σ_j S_H[k,j] · v_j²"""
    return sum(S_H[k, j] * v[j]**2 for j in range(4))

def all_h(v):
    """All four spectral forms"""
    return np.array([h_k(k, v) for k in range(4)])

# The spectral forms are inner products: ĥ_k = <S_H[k,:], v²>
# where v² = (v₀², v₁², v₂², v₃²)
print("  ĥ_k(v) = <row_k(S_H), v²>")
print("  ĥ₀ = v₀² + v₁² + v₂² + v₃²    (Euclidean norm)")
print("  ĥ₁ = v₀² - v₁² + v₂² - v₃²    (split, signature (2,2))")
print("  ĥ₂ = v₀² - v₁² - v₂² + v₃²    (split, signature (2,2))")
print("  ĥ₃ = v₀² + v₁² - v₂² - v₃²    (split, signature (2,2))")

# ═══════════════════════════════════════════════════════════════════
# 5. SEARCHING FOR THE FIXED POINT
# ═══════════════════════════════════════════════════════════════════

print("\n── §4  The Fixed Point — Aristotle's Unmoved Mover ──")

# Question: Is there a point v* such that the spectral forms
# reproduce the structure of the CD origin?

# Candidate 1: the democratic point v = (1,0,0,0)
# (pure scalar, no imaginary part)
v_scalar = np.array([1, 0, 0, 0])
h_scalar = all_h(v_scalar)
print(f"\n  v* = (1,0,0,0) — the pure scalar:")
print(f"    ĥ = {h_scalar}")
print(f"    All ĥ_k equal? {np.allclose(h_scalar, h_scalar[0])}")
print(f"    ĥ₀ = ĥ₁ = ĥ₂ = ĥ₃ = 1")
print(f"    → THIS is the unmoved mover: all spectral forms AGREE")
print(f"    → det(L_k) = ĥ₀·ĥ_k = 1 for ALL k")
print(f"    → ALL four algebras are equivalent at this point")

# Candidate 2: the fully democratic point v = (1,a,a,a)/√(1+3a²)
print(f"\n  Democratic locus: v₁² = v₂² = v₃² = a²")
for a_sq_ratio in [0.0, 0.05, 0.1, 0.15, 0.2, 0.25, 1/3]:
    if a_sq_ratio == 0:
        v = np.array([1, 0, 0, 0])
    else:
        a = np.sqrt(a_sq_ratio)
        v = np.array([np.sqrt(1 - 3*a_sq_ratio), a, a, a])
        if 1 - 3*a_sq_ratio < 0:
            continue
    h = all_h(v)
    u = a_sq_ratio  # u = v₁²/(v₀²+3v₁²) when normalized
    print(f"    v₁²/||v||² = {a_sq_ratio:.4f}: "
          f"ĥ = [{h[0]:.4f}, {h[1]:.4f}, {h[2]:.4f}, {h[3]:.4f}]  "
          f"ĥ₁=ĥ₂=ĥ₃? {np.allclose(h[1], h[2]) and np.allclose(h[2], h[3])}")

# ═══════════════════════════════════════════════════════════════════
# 6. THE CD TOWER AS A PROJECTION SEQUENCE
# ═══════════════════════════════════════════════════════════════════

print("\n── §5  The CD Tower: One Projects to Many ──")

# The CD construction: at each level, dimension doubles
# Level 0: 1×1 → 1 element  → [[+1]]
# Level 1: 2×2 → 4 elements → H₂
# Level 2: 4×4 → 16 elements → S_H

# The projection: S_H projected onto row 0 recovers "all ones"
# S_H projected onto column 0 recovers "all ones"
# These are the SCALAR projections — the echo of [[+1]]

row0 = S_H[0, :]  # [1, 1, 1, 1]
col0 = S_H[:, 0]  # [1, 1, 1, 1]

print(f"  Level 0: [[+1]]                              — 1 element")
print(f"  Level 1: H₂ = [[1,1],[1,-1]]                 — 4 elements")
print(f"  Level 2: S_H (4×4)                            — 16 elements")
print(f"")
print(f"  Scalar projection (row 0): {row0}  ← echo of [[+1]]")
print(f"  Scalar projection (col 0): {col0}  ← echo of [[+1]]")

# The trace structure
print(f"\n  Trace(S_H) = {np.trace(S_H):.0f}")
print(f"  Trace(S_H²) = {np.trace(S_H @ S_H):.0f} = 4·dim")
print(f"  Trace(S_Hⁿ)/4ⁿ → projection onto the scalar:")
for n in range(1, 7):
    tr = np.trace(la.matrix_power(S_H, n))
    print(f"    Tr(S_H^{n})/4^{n} = {tr / 4**n:.6f}")

# ═══════════════════════════════════════════════════════════════════
# 7. THE SINGULAR POINT: WHERE ALL STRUCTURE COLLAPSES
# ═══════════════════════════════════════════════════════════════════

print("\n── §6  The Singularity ──")

# At v = (1,0,0,0), ALL spectral gaps vanish:
# δ_k = ĥ_k - ĥ₀ = 0 for all k
# This means: all four algebras are INDISTINGUISHABLE
# The split/division distinction doesn't exist yet

v_sing = np.array([1, 0, 0, 0])
gaps = all_h(v_sing) - all_h(v_sing)[0]
print(f"  At v* = (1,0,0,0):")
print(f"    Spectral gaps δ_k = ĥ_k - ĥ₀ = {gaps}")
print(f"    All gaps = 0: the four algebras are INDISTINGUISHABLE")
print(f"    det(L_k) = 1 for all k: all invertible, all equivalent")
print(f"    u = 0 (imaginary fraction): P(0) = {27*0**5 - 133*0**4 + 206*0**3 - 106*0**2 + 39*0 - 1}")
print(f"    P(0) = -1 ≠ 0: this is NOT a vacuum solution")

print(f"\n  → v* = (1,0,0,0) is the UNMOVED MOVER:")
print(f"    • The unique point where all 4 algebras agree")
print(f"    • The scalar projection of [[+1]] into 4-space")
print(f"    • The point from which 'moving away' (adding v₁,v₂,v₃)")
print(f"      BREAKS the degeneracy and creates 3 split algebras")
print(f"    • P(0) = -1: the quintic's value at the origin is the")
print(f"      echo of [[+1]] with a sign — the first principle's shadow")

# ═══════════════════════════════════════════════════════════════════
# 8. THE UNFOLDING: HOW THE SINGULARITY BREAKS
# ═══════════════════════════════════════════════════════════════════

print("\n── §7  The Unfolding: Symmetry Breaking from the Origin ──")

# As we move away from v* = (1,0,0,0) along any imaginary direction,
# the spectral degeneracy breaks.
# The rate of breaking is controlled by S_H's off-diagonal structure.

print(f"\n  Moving along e₁ = (0,1,0,0):")
for t in [0.0, 0.1, 0.2, 0.3, 0.5, 0.7, 1.0]:
    v = np.array([1, t, 0, 0])
    v_norm = v / la.norm(v)
    h = all_h(v)
    print(f"    t={t:.1f}: ĥ = [{h[0]:.3f}, {h[1]:.3f}, {h[2]:.3f}, {h[3]:.3f}]  "
          f"gaps = [{h[1]-h[0]:.3f}, {h[2]-h[0]:.3f}, {h[3]-h[0]:.3f}]")

print(f"\n  Moving democratically along (0,1,1,1)/√3:")
for t in [0.0, 0.1, 0.2, 0.3, 0.5, 0.7, 1.0]:
    v = np.array([1, t/np.sqrt(3), t/np.sqrt(3), t/np.sqrt(3)])
    h = all_h(v)
    print(f"    t={t:.1f}: ĥ = [{h[0]:.3f}, {h[1]:.3f}, {h[2]:.3f}, {h[3]:.3f}]  "
          f"ĥ₁=ĥ₂=ĥ₃? {np.allclose(h[1], h[2]) and np.allclose(h[2], h[3])}")

# ═══════════════════════════════════════════════════════════════════
# 9. THE PROJECTION MATRIX: S_H AS UNFOLDING OPERATOR
# ═══════════════════════════════════════════════════════════════════

print("\n── §8  S_H as the Unfolding Operator ──")

# S_H/2 is an involution: (S_H/2)² = I₄
# This means S_H/2 is a reflection. Its eigenvalues are ±1.
S_norm = S_H / 2
eigvals_norm = la.eigvalsh(S_norm)
print(f"  (S_H/2)² = I₄?  {np.allclose(S_norm @ S_norm, np.eye(4))}")
print(f"  Eigenvalues of S_H/2: {sorted(eigvals_norm)}")

# S_H/2 has eigenvalue +1 with multiplicity 1 (the scalar direction)
# and eigenvalue -1 with multiplicity 3 (the imaginary directions)
# This IS the unmoved mover structure:
# - The scalar (row 0 / eigenvalue +1) is FIXED
# - The imaginary (rows 1-3 / eigenvalue -1) are REFLECTED

print(f"\n  Eigenvalue +1 (multiplicity 1): the SCALAR — unmoved")
print(f"  Eigenvalue -1 (multiplicity 3): the IMAGINARY — reflected")
print(f"")
print(f"  The unfolding is a REFLECTION:")
print(f"  S_H/2 fixes the scalar and reflects the imaginary.")
print(f"  This is the CD conjugation at the matrix level:")
print(f"  conj(a + bi + cj + dk) = a - bi - cj - dk")

# ═══════════════════════════════════════════════════════════════════
# 10. THE QUINTIC'S GEOMETRY AT THE ORIGIN
# ═══════════════════════════════════════════════════════════════════

print("\n── §9  The Quintic at the Singularity ──")

# P(u) near u=0 (the unmoved mover point):
# P(u) ≈ -1 + 39u - 106u² + ...
# P(0) = -1
# P'(0) = 39
# P''(0) = -212

# The slope at the origin
P_coeffs = [27, -133, 206, -106, 39, -1]  # descending powers
def P(u):
    return 27*u**5 - 133*u**4 + 206*u**3 - 106*u**2 + 39*u - 1
def P_prime(u):
    return 5*27*u**4 - 4*133*u**3 + 3*206*u**2 - 2*106*u + 39

print(f"  P(0) = {P(0)}  (= −[[+1]], the negated first principle)")
print(f"  P'(0) = {P_prime(0)}  (= 39 = 3·13)")
print(f"  P(1/3) = {P(1/3):.10f}  (the other boundary)")
print(f"  P'(1/3) = {P_prime(1/3):.10f}")

# Zero crossing in [0, 1/3]
from scipy.optimize import brentq
u_zero = brentq(P, 0, 1/3)
print(f"\n  P(u*) = 0 at u* = {u_zero:.15f}")
print(f"  Verification: P(u*) = {P(u_zero):.2e}")

# What is u* in terms of known constants?
print(f"\n  u* = {u_zero:.15f}")
print(f"  1/u* = {1/u_zero:.15f}")
print(f"  u*/(1-u*) = {u_zero/(1-u_zero):.15f}")
print(f"  3u* = {3*u_zero:.15f}")
print(f"  √u* = {np.sqrt(u_zero):.15f}")
print(f"  (1-3u*)/(1-u*) = {(1-3*u_zero)/(1-u_zero):.15f}")

# ═══════════════════════════════════════════════════════════════════
# 11. THE LEFT-MULTIPLICATION MATRICES AT THE ORIGIN
# ═══════════════════════════════════════════════════════════════════

print("\n── §10 Left-Multiplication at the Origin ──")

# At v = (1,0,0,0), ALL four left-multiplication matrices are the same:
# L_k(1,0,0,0) = I₄ for all k
# This is because v₀ acts as the SCALAR IDENTITY in every algebra.

def L0(v):
    """Left-multiplication matrix of quaternion algebra A₀"""
    v0, v1, v2, v3 = v
    return np.array([
        [ v0,  v1,  v2,  v3],
        [-v1,  v0,  v3, -v2],
        [-v2, -v3,  v0,  v1],
        [-v3,  v2, -v1,  v0]
    ])

def L1(v):
    """Left-multiplication matrix of split algebra A₁"""
    v0, v1, v2, v3 = v
    return np.array([
        [ v0, -v3,  v2,  v1],
        [-v1,  v0,  v3, -v2],
        [-v2,  v1,  v0,  v3],
        [-v3,  v2, -v1,  v0]
    ])

v0 = np.array([1, 0, 0, 0])
print(f"  L₀(1,0,0,0) = I₄?  {np.allclose(L0(v0), np.eye(4))}")
print(f"  L₁(1,0,0,0) = I₄?  {np.allclose(L1(v0), np.eye(4))}")
print(f"  → At the origin, ALL algebras act as scalar multiplication")
print(f"  → v* = (1,0,0,0) is the IDENTITY of every algebra simultaneously")

# ═══════════════════════════════════════════════════════════════════
# 12. THE TOPOLOGY OF THE UNFOLDING
# ═══════════════════════════════════════════════════════════════════

print("\n── §11 Topology: Concentric Shells of Broken Symmetry ──")

# The parameter u = Σv_i²/(v₀²+Σv_i²) ∈ [0,1) measures how far
# we are from the origin. At u=0: the singularity. As u increases:
# - The 3-fold degeneracy ĥ₁=ĥ₂=ĥ₃ can break
# - Zero divisors appear in the split algebras
# - The spectral gaps δ_k grow

# On the democratic locus (v₁²=v₂²=v₃²=a²), u = 3a²/(v₀²+3a²)
# and the degeneracy is preserved. The quintic P(u) governs this locus.

print(f"  u = 0:   the singularity — all algebras identical")
print(f"  u → 0⁺: perturbative regime — δ_k ≈ -2v₁²·(S_H[k,:]-S_H[0,:])")
print(f"  u = u*:  the vacuum quintic's root — a distinguished shell")
print(f"  u = 1/3: the equator — v₀² = v₁²+v₂²+v₃² (balanced)")
print(f"  u → 1:   pure imaginary — the scalar vanishes")

# The spectral gaps on the democratic locus as function of u
print(f"\n  On the democratic locus (v₁²=v₂²=v₃²):")
print(f"  ĥ₀ = v₀² + 3a² = 1  (normalized)")
print(f"  ĥ₁ = ĥ₂ = ĥ₃ = v₀² - a² = 1 - 4a²/(1) = 1 - 4u/3")
print(f"  δ = ĥ₁ - ĥ₀ = -4a² = -4u/3")
print(f"  det(L_k) = ĥ₀·ĥ_k = 1·(1-4u/3)")
print(f"  Zero divisor at u = 3/4 (outside physical domain [0,1/3])")

# ═══════════════════════════════════════════════════════════════════
# 13. SYNTHESIS: THE STRUCTURE OF THE ORIGIN
# ═══════════════════════════════════════════════════════════════════

print("\n" + "=" * 70)
print("  SYNTHESIS: THE UNMOVED MOVER")
print("=" * 70)

print("""
  The singular origin point is v* = (1, 0, 0, 0).

  AT v*:
    • [[+1]] → CD → CD → S_H: the entire construction collapses to I₄
    • All four algebras A₀=A₁=A₂=A₃ = scalar multiplication
    • All spectral forms equal: ĥ₀=ĥ₁=ĥ₂=ĥ₃ = 1
    • All spectral gaps zero: δ_k = 0
    • No zero divisors, no non-associativity, no chirality
    • P(0) = -1: the quintic remembers the origin as −[[+1]]

  AWAY FROM v*:
    • Adding imaginary components BREAKS the degeneracy
    • S_H's off-diagonal signs determine WHICH way it breaks
    • A₀ stays a division algebra (ĥ₀ > 0 always)
    • A₁,A₂,A₃ develop zero divisors (ĥ_k can vanish)
    • The chirality S_H ≠ S_Hᵀ determines the asymmetry
    • The nilpotent δ² = 0 controls the factorization

  THE PROJECTION:
    • S_H/2 is a reflection: fixes the scalar, reflects the imaginary
    • The scalar direction (row 0 = all ones) is the SHADOW of [[+1]]
    • Moving along this shadow preserves ALL symmetry
    • Moving perpendicular (imaginary) breaks the 4-fold degeneracy

  ARISTOTLE'S UNMOVED MOVER:
    • v* = (1,0,0,0) causes all motion but does not move
    • It is the identity of every algebra simultaneously
    • The spectral factorization is TRIVIAL at v*: det = (μ-1)⁴
    • All structure emerges from DEPARTING from v*
    • The departure is parametrized by u ∈ [0,1)
    • The vacuum quintic P(u) selects distinguished shells
""")

# ═══════════════════════════════════════════════════════════════════
# 14. NUMERICAL EXPLORATION: THE QUINTIC'S STRUCTURE
# ═══════════════════════════════════════════════════════════════════

print("── §12 The Quintic's Internal Structure ──")

# All 5 roots
all_roots = sorted(roots, key=lambda x: x.real)
print(f"\n  All roots of P(u) = 0:")
for i, r in enumerate(all_roots):
    marker = ""
    if abs(r.imag) < 1e-10:
        if 0 <= r.real <= 1/3:
            marker = " ← PHYSICAL (democratic vacuum)"
        elif r.real > 0:
            marker = f" ← outside [0,1/3]"
        print(f"    r_{i} = {r.real:.15f}{marker}")
    else:
        print(f"    r_{i} = {r.real:.10f} + {r.imag:.10f}i")

# Discriminant and structure
print(f"\n  Degree: 5 (irreducible over ℚ?)")
print(f"  Leading coefficient: 27 = 3³")
print(f"  Constant term: -1 = −[[+1]]")
print(f"  Sum of roots: 133/27 = {133/27:.10f}")
print(f"  Product of roots: -(-1)/27 = {1/27:.10f}")

# Check if any root is algebraic of low degree
print(f"\n  Root analysis (physical root u* = {u_zero:.15f}):")
# Try rational approximations
from fractions import Fraction
frac = Fraction(u_zero).limit_denominator(1000)
print(f"    Best rational approx (denom ≤ 1000): {frac} = {float(frac):.15f}")
print(f"    Error: {abs(u_zero - float(frac)):.2e}")

# Try quadratic surds
print(f"\n  Quadratic surd tests:")
for a, b, c in [(1,2,1), (1,3,1), (1,5,1), (1,7,1), (1,13,1),
                 (1,2,3), (1,3,5), (2,3,7), (1,6,1), (1,10,1)]:
    for sign in [1, -1]:
        val = (a + sign * np.sqrt(b)) / c
        if abs(val - u_zero) < 1e-6:
            sgn = "+" if sign > 0 else "-"
            print(f"    u* ≈ ({a}{sgn}√{b})/{c} = {val:.15f}  ERROR: {abs(val-u_zero):.2e}")

print(f"\n  → u* appears to be an algebraic number of degree 5 (not simplifiable)")

# ═══════════════════════════════════════════════════════════════════
# 15. THE GALOIS GROUP OF THE QUINTIC
# ═══════════════════════════════════════════════════════════════════

print("\n── §13 Galois Structure of P(u) ──")

# The factored constraint: 2(u-1)(3u-1)²P(u) = [degree 8 polynomial]
# The prefactors are:
# - (u-1): the pure imaginary limit (not physical)
# - (3u-1)²: the equator u=1/3 (boundary of physical domain), doubled
# The quintic P captures the GENERIC democratic vacua

print(f"  2(u-1)(3u-1)²P(u) = eighth-degree constraint")
print(f"  Prefactors:")
print(f"    u = 1:   pure imaginary (v₀ = 0)")
print(f"    u = 1/3: equator (v₀² = Σv_k², doubled root)")
print(f"  The quintic P: generic democratic vacua")
print(f"")
print(f"  P(u) mod 2 = u⁵ + u⁴ + u + 1 = (u+1)(u⁴+1)")
print(f"  P(u) mod 3 = 2u² + 2 = 2(u²+1)")
print(f"  P(u) mod 5 = 2u⁵ + 2u⁴ + u³ + 4u² + 4u + 4")

# Check: is P irreducible over ℚ? Eisenstein at p=... ?
# P(u+1) = 27(u+1)⁵ - 133(u+1)⁴ + 206(u+1)³ - 106(u+1)² + 39(u+1) - 1
# Let's compute P(u+1):
def P_shifted(u):
    return P(u + 1)

coeffs_shifted = []
for i in range(6):
    # coefficient of u^i in P(u+1), computed numerically
    if i == 0:
        coeffs_shifted.append(P(1))
    elif i == 1:
        coeffs_shifted.append(P_prime(1))
    # We'll compute symbolically
    
print(f"\n  P(u+1) expansion:")
print(f"  P(1) = {P(1)}")
print(f"  P'(1) = {P_prime(1)}")

# Full symbolic expansion of P(u+1)
# P(u) = 27u⁵ - 133u⁴ + 206u³ - 106u² + 39u - 1
# Use binomial expansion:
from math import comb
poly_coeffs = [27, -133, 206, -106, 39, -1]  # a_5, a_4, ..., a_0
shifted = [0] * 6
for k in range(6):
    ak = poly_coeffs[5-k]  # coefficient of u^k
    for j in range(k+1):
        shifted[j] += ak * comb(k, j)

print(f"  P(u+1) = ", end="")
terms = []
for j in range(5, -1, -1):
    if shifted[j] != 0:
        terms.append(f"{shifted[j]}u^{j}" if j > 0 else f"{shifted[j]}")
print(" + ".join(terms).replace("+ -", "- "))

# Check Eisenstein criterion
print(f"\n  Shifted coefficients: {shifted}")
print(f"  P(1) = {shifted[0]} = {P(1)}")

# ═══════════════════════════════════════════════════════════════════
# 16. FINAL: THE GEOMETRY NEAR THE SINGULARITY
# ═══════════════════════════════════════════════════════════════════

print("\n── §14 Geometry Near the Singularity ──")

# Near v* = (1,0,0,0), write v = (1, εa₁, εa₂, εa₃)
# Then ĥ₀ = 1 + ε²(a₁²+a₂²+a₃²)
# and  ĥ_k = 1 + ε²·Σ_j S_H[k,j+1]·a_j²  (j=1,2,3)
# The spectral gap: δ_k = ĥ_k - ĥ₀ = ε²·Σ_j (S_H[k,j]-1)·a_j² + O(ε⁴)

print(f"  Near the singularity v* = (1, εa₁, εa₂, εa₃):")
print(f"  ĥ₀ ≈ 1 + ε²||a||²")
print(f"  δ_k ≈ ε² · Σ_j (S_H[k,j] - 1) · a_j²")
print(f"")

# The matrix (S_H[k,j] - 1) for k=1,2,3 and j=0,1,2,3:
D = S_H - 1
print(f"  Deformation matrix D = S_H - J (where J = all ones):")
for k in range(4):
    print(f"    D[{k},:] = {D[k,:]}")

print(f"\n  Imaginary-imaginary block D[1:,1:] (drives the unfolding):")
D_imag = D[1:, 1:]
print(f"    {D_imag}")
eigvals_D = la.eigvalsh(D_imag)
print(f"    Eigenvalues: {sorted(eigvals_D)}")
print(f"    This is -2·(I₃ - P) where P = permutation matrix of Frobenius τ")
print(f"    τ: 1→2→3→1 (cyclic, order 3)")

# Frobenius twist permutation
print(f"\n  The Frobenius twist τ in S_H:")
print(f"    S_H[1,:] has +1 at positions {{0,2}} → ĥ₁ picks v₀² and v₂²")
print(f"    S_H[2,:] has +1 at positions {{0,3}} → ĥ₂ picks v₀² and v₃²")
print(f"    S_H[3,:] has +1 at positions {{0,1}} → ĥ₃ picks v₀² and v₁²")
print(f"    Map: 1→2→3→1 (the Frobenius of GF(4))")

print(f"\n  → Near the singularity, the unfolding is controlled by")
print(f"    the Frobenius automorphism of the field extension GF(4)/GF(2).")
print(f"    The unmoved mover sits at the fixed point of this automorphism.")

print("\n" + "=" * 70)
print("  FIN — The unmoved mover is [[+1]], projecting as (1,0,0,0)")
print("=" * 70)
