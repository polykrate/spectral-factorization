#!/usr/bin/env python3
"""
══════════════════════════════════════════════════════════════════════
  PERTURBATION DU MOTEUR IMMOBILE & REDISTRIBUTION PAR LE GENOS
══════════════════════════════════════════════════════════════════════

Le moteur immobile est v* = (1,0,0,0).
Quand on le perturbe : v = (1, εa₁, εa₂, εa₃), que se passe-t-il ?

Questions :
  1. Quelles perturbations brisent quelles symétries ?
  2. Comment le genos (les 3 générations) redistribue l'excès ?
  3. Existe-t-il des perturbations qui s'autoéquilibrent ?
  4. Quel est le rôle du twist de Frobenius τ: 1→2→3→1 ?
══════════════════════════════════════════════════════════════════════
"""

import numpy as np
import numpy.linalg as la
from scipy.optimize import brentq, minimize
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec

S_H = np.array([
    [1,  1,  1,  1],
    [1, -1,  1, -1],
    [1, -1, -1,  1],
    [1,  1, -1, -1]
], dtype=float)

def h_all(v):
    """Les 4 formes spectrales ĥ_k(v) = <S_H[k,:], v²>"""
    v2 = v**2
    return S_H @ v2

def gaps(v):
    """Gaps spectraux δ_k = ĥ_k - ĥ₀"""
    h = h_all(v)
    return h[1:] - h[0]

def P(u):
    """Quintique du vide"""
    return 27*u**5 - 133*u**4 + 206*u**3 - 106*u**2 + 39*u - 1

print("=" * 72)
print("  PERTURBATION DU MOTEUR & REDISTRIBUTION PAR LE GENOS")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════
# §1  LOIS DE CONSERVATION — ce que la perturbation ne peut briser
# ═══════════════════════════════════════════════════════════════════

print("\n── §1  Lois de conservation (invariantes sous perturbation) ──")

print("""
  Les formes spectrales obéissent à deux identités EXACTES :
  
  (C1) Walsh :   Σ ĥ_k = 4v₀²              [somme des lignes de S_H]
  (C2) Parseval : Σ ĥ_k² = 4·Σ v_j⁴         [orthogonalité de S_H]
  
  Et les gaps δ_k = ĥ_k − ĥ₀ satisfont :
  
  (C3) Somme :   Σ δ_k = 4v₀² − 4ĥ₀ = −4(v₁²+v₂²+v₃²)
  (C4) Parseval : Σ δ_k² = 4(Σv_j⁴) − 4ĥ₀² + 2ĥ₀·(Σδ_k) [dérivé de C2]
""")

# Vérification numérique
np.random.seed(42)
for _ in range(5):
    v = np.random.randn(4)
    v = v / la.norm(v)  # normalisé
    h = h_all(v)
    d = gaps(v)
    walsh = sum(h) - 4*v[0]**2
    parseval = sum(h**2) - 4*sum(v**4)
    gap_sum = sum(d) + 4*(v[1]**2 + v[2]**2 + v[3]**2)
    print(f"  v={np.round(v,3)} : Walsh={walsh:.1e}, Parseval={parseval:.1e}, "
          f"GapSum={gap_sum:.1e}")

# ═══════════════════════════════════════════════════════════════════
# §2  MODES DE PERTURBATION — les 3 directions primordiales
# ═══════════════════════════════════════════════════════════════════

print("\n── §2  Les 3 modes de perturbation primordiales ──")
print("""
  Depuis v* = (1,0,0,0), les perturbations vivent dans ℝ³ imaginaire.
  Trois modes fondamentaux (et leurs combinaisons) :
""")

# Perturbation le long de e₁, e₂, e₃
modes = {
    "e₁ = (0,1,0,0)": np.array([0,1,0,0]),
    "e₂ = (0,0,1,0)": np.array([0,0,1,0]),
    "e₃ = (0,0,0,1)": np.array([0,0,0,1]),
}

print(f"  {'Mode':<20s}  {'δ₁':>8s}  {'δ₂':>8s}  {'δ₃':>8s}  "
      f"{'Σδ_k':>8s}  Symétrie brisée")
print(f"  {'─'*20}  {'─'*8}  {'─'*8}  {'─'*8}  {'─'*8}  {'─'*25}")

for name, direction in modes.items():
    eps = 0.3
    v = np.array([1.0, 0, 0, 0]) + eps * direction
    v = v / la.norm(v)
    d = gaps(v)
    sym = ""
    if np.allclose(d[0], d[1]) and np.allclose(d[1], d[2]):
        sym = "aucune (démocratique)"
    elif np.allclose(d[0], d[1]):
        sym = "δ₃ ≠ δ₁=δ₂"
    elif np.allclose(d[0], d[2]):
        sym = "δ₂ ≠ δ₁=δ₃"
    elif np.allclose(d[1], d[2]):
        sym = "δ₁ ≠ δ₂=δ₃"
    else:
        sym = "tout brisé"
    print(f"  {name:<20s}  {d[0]:+8.4f}  {d[1]:+8.4f}  {d[2]:+8.4f}  "
          f"{sum(d):+8.4f}  {sym}")

# Modes mixtes
mixed_modes = {
    "(0,1,1,0)/√2":  np.array([0,1,1,0])/np.sqrt(2),
    "(0,1,0,1)/√2":  np.array([0,1,0,1])/np.sqrt(2),
    "(0,0,1,1)/√2":  np.array([0,0,1,1])/np.sqrt(2),
    "(0,1,1,1)/√3":  np.array([0,1,1,1])/np.sqrt(3),
    "(0,1,-1,0)/√2": np.array([0,1,-1,0])/np.sqrt(2),
    "(0,1,1,-1)/√3": np.array([0,1,1,-1])/np.sqrt(3),
}

print(f"\n  {'Mode mixte':<20s}  {'δ₁':>8s}  {'δ₂':>8s}  {'δ₃':>8s}  "
      f"{'Σδ_k':>8s}  Symétrie")
print(f"  {'─'*20}  {'─'*8}  {'─'*8}  {'─'*8}  {'─'*8}  {'─'*25}")

for name, direction in mixed_modes.items():
    eps = 0.3
    v = np.array([1.0, 0, 0, 0]) + eps * direction
    v = v / la.norm(v)
    d = gaps(v)
    sym = ""
    if np.allclose(d[0], d[1]) and np.allclose(d[1], d[2]):
        sym = "DÉMOCRATIQUE"
    elif np.allclose(d[0], d[1]):
        sym = "δ₁=δ₂ ≠ δ₃"
    elif np.allclose(d[0], d[2]):
        sym = "δ₁=δ₃ ≠ δ₂"
    elif np.allclose(d[1], d[2]):
        sym = "δ₂=δ₃ ≠ δ₁"
    else:
        sym = "tout brisé"
    print(f"  {name:<20s}  {d[0]:+8.4f}  {d[1]:+8.4f}  {d[2]:+8.4f}  "
          f"{sum(d):+8.4f}  {sym}")

# ═══════════════════════════════════════════════════════════════════
# §3  LA MATRICE DE REDISTRIBUTION — comment S_H répartit l'excès
# ═══════════════════════════════════════════════════════════════════

print("\n── §3  La matrice de redistribution (comment S_H répartit l'excès) ──")

print("""
  Quand on perturbe v* par δv = (0, εa₁, εa₂, εa₃), l'excès 
  d'énergie imaginaire ε²(a₁² + a₂² + a₃²) est redistribué par S_H :
  
  ĥ_k = 1 + ε² · Σ_j S_H[k,j] · a_j²
  
  Le gain/perte de chaque ĥ_k est contrôlé par la LIGNE k de S_H.
  Chaque ligne « voit » les composantes imaginaires avec des SIGNES :
""")

print(f"  Redistribution par ligne (portion imaginaire S_H[k, 1:4]) :")
labels = ["ĥ₀ (norme)", "ĥ₁ (split 1)", "ĥ₂ (split 2)", "ĥ₃ (split 3)"]
for k in range(4):
    signs = S_H[k, 1:]
    pos = [f"v_{j+1}²" for j in range(3) if signs[j] > 0]
    neg = [f"v_{j+1}²" for j in range(3) if signs[j] < 0]
    eq = " + ".join(pos) if pos else "rien"
    if neg:
        eq += " − " + " − ".join(neg)
    print(f"  {labels[k]:>16s} : S[{k},1:4] = {signs.astype(int)}  "
          f"→  Δĥ_{k} ∝ {eq}")

print(f"""
  ★ ĥ₀ absorbe TOUT l'excès positivement : Δĥ₀ = Σ a_j² (toujours +)
    C'est la norme euclidienne — elle ne peut que CROÎTRE.
    
  ★ ĥ₁, ĥ₂, ĥ₃ redistribuent avec des SIGNES alternés :
    Chaque split absorbe UNE composante et rejette les deux autres.
    Le twist de Frobenius τ : 1→2→3→1 détermine QUI absorbe QUOI :
""")

print(f"  Le twist de Frobenius τ dans la redistribution :")
print(f"    ĥ₁ absorbe +v₂² (index τ(1)=2) et rejette −v₁², −v₃²")
print(f"    ĥ₂ absorbe +v₃² (index τ(2)=3) et rejette −v₁², −v₂²")
print(f"    ĥ₃ absorbe +v₁² (index τ(3)=1) et rejette −v₂², −v₃²")
print(f"")
print(f"    Chaque algèbre split A_k reçoit l'excès de la composante")
print(f"    PRÉCÉDENTE dans le cycle τ, pas la sienne propre !")
print(f"    C'est un mécanisme de redistribution CROISÉE.")

# ═══════════════════════════════════════════════════════════════════
# §4  BALANCE — quand l'excès s'autoéquilibre
# ═══════════════════════════════════════════════════════════════════

print("\n── §4  Conditions d'équilibre ──")

print(f"""
  L'excès total est contraint par (C3) : Σδ_k = −4·Σv_j²_imag
  Il est TOUJOURS négatif (l'excès coule VERS ĥ₀, le puits).
  
  Trois niveaux d'équilibre possibles :
""")

# Équilibre 1 : démocratique (ĥ₁=ĥ₂=ĥ₃)
print(f"  ═══ ÉQUILIBRE 1 : Démocratique (ĥ₁=ĥ₂=ĥ₃) ═══")
print(f"  Condition : v₁²=v₂²=v₃² (magnitudes égales)")
print(f"  → L'excès est réparti également entre les 3 splits")
print(f"  → δ₁ = δ₂ = δ₃ = −4v₁²/3... non, calculons :")

# Sur le locus démocratique v=(v₀, a, a, a) :
print(f"\n  Sur le locus démocratique v = (v₀, a, a, a) normalisé :")
for a in [0.0, 0.1, 0.2, 0.3, 0.4, 0.5]:
    v0 = np.sqrt(max(0, 1 - 3*a**2))
    if 1 - 3*a**2 < 0:
        continue
    v = np.array([v0, a, a, a])
    h = h_all(v)
    d = gaps(v)
    # Le gap spectral
    det_split = h[0] * h[1]  # det de L₁
    print(f"    a={a:.2f}: ĥ₀={h[0]:.4f}, ĥ₁₂₃={h[1]:.4f}, "
          f"δ={d[0]:+.4f}, det(L_k)={det_split:.4f}, "
          f"ĥ₁=ĥ₂=ĥ₃? {np.allclose(h[1],h[2]) and np.allclose(h[2],h[3])}")

# Équilibre 2 : paire + singlet
print(f"\n  ═══ ÉQUILIBRE 2 : Paire + Singlet (2 ĥ égaux, 1 différent) ═══")
print(f"  3 sous-cas selon lequel est le singlet :")
subcases = [
    ("δ₂=δ₃ ≠ δ₁", "v₂²=v₃² ≠ v₁²", np.array([1, 0.4, 0.2, 0.2])),
    ("δ₁=δ₃ ≠ δ₂", "v₁²=v₃² ≠ v₂²", np.array([1, 0.2, 0.4, 0.2])),
    ("δ₁=δ₂ ≠ δ₃", "v₁²=v₂² ≠ v₃²", np.array([1, 0.2, 0.2, 0.4])),
]
for label, cond, v_raw in subcases:
    v = v_raw / la.norm(v_raw)
    h = h_all(v)
    d = gaps(v)
    print(f"    {label}: {cond}")
    print(f"      ĥ = [{h[0]:.4f}, {h[1]:.4f}, {h[2]:.4f}, {h[3]:.4f}]  "
          f"δ = [{d[0]:+.4f}, {d[1]:+.4f}, {d[2]:+.4f}]")

# Équilibre 3 : zéro diviseur (un ĥ_k = 0)
print(f"\n  ═══ ÉQUILIBRE 3 : Zéro-diviseur (un ĥ_k = 0) ═══")
print(f"  Le point critique où une algèbre split perd l'inversibilité.")

# Pour ĥ₁ = 0 : v₀² + v₂² = v₁² + v₃²
# Sur le locus démocratique : ĥ₁ = 1-4a² = 0 → a² = 1/4 → a = 1/2
v_zd = np.array([np.sqrt(1/4), 0.5, 0.5, 0.5])  # a = 1/2 mais v₀²+3a²=1 → v₀²=1/4
v_zd = v_zd / la.norm(v_zd)
h_zd = h_all(v_zd)
print(f"  Démocratique + zéro-diviseur: v = {np.round(v_zd, 4)}")
print(f"    ĥ = {np.round(h_zd, 6)}")
print(f"    u = {v_zd[1]**2:.6f} (fraction imaginaire)")

# Testons le point non-démocratique (0, 1, 1, 0) normalisé
v_zd2 = np.array([0, 1, 1, 0]) / np.sqrt(2)
h_zd2 = h_all(v_zd2)
print(f"\n  Non-démocratique: v = (0,1,1,0)/√2")
print(f"    ĥ = {np.round(h_zd2, 6)}")
print(f"    ĥ₁=0 ✓, ĥ₀=1 : A₁ a un zéro-diviseur mais A₀ reste inversible")

# ═══════════════════════════════════════════════════════════════════
# §5  LE GENOS COMME MÉCANISME DE REDISTRIBUTION
# ═══════════════════════════════════════════════════════════════════

print("\n── §5  Le genos : mécanisme de redistribution croisée ──")

print(f"""
  Le genos est la structure de 3 générations portée par τ : 1→2→3→1.
  
  Pensons-le comme un système de VASES COMMUNICANTS :
  
     v₁² ──┐           ┌── ĥ₃ (absorbe v₁²)
     v₂² ──┤── S_H ──→─┤── ĥ₁ (absorbe v₂²)  
     v₃² ──┘           └── ĥ₂ (absorbe v₃²)
                 ↑
            twist τ⁻¹
  
  Chaque composante v_j² ALIMENTE l'algèbre du voisin (pas la sienne) !
  v₁² nourrit ĥ₃, v₂² nourrit ĥ₁, v₃² nourrit ĥ₂.
  
  C'est un circuit à 3 corps : 1 → 3 → 2 → 1 (le cycle τ⁻¹).
""")

# Visualisons le flux d'excès
print(f"  Matrice des flux (contribution de v_j² à δ_k) :")
print(f"  Rappel : δ_k = Σ_j (S_H[k,j] - S_H[0,j]) · v_j²")
print(f"           = Σ_j (S_H[k,j] - 1) · v_j²  pour j=1,2,3")
print()

D = S_H[1:, 1:] - 1  # La matrice de déformation (S_H[k,j] - 1 pour k,j ∈ {1,2,3})
print(f"  Matrice de déformation D[k,j] = S_H[k+1, j+1] - 1 :")
for k in range(3):
    row = D[k]
    print(f"    δ_{k+1} = {int(row[0]):+d}·v₁² {int(row[1]):+d}·v₂² {int(row[2]):+d}·v₃²")

print(f"""
  Structure de D :
    D = [[-2,  0, -2],    diag = -2 (tous rejettent leur propre v_k²)
         [-2, -2,  0],    off-diag: 0 ou -2
         [ 0, -2, -2]]    un seul 0 par ligne (le PARTENAIRE absorbé)
  
  Le 0 dans chaque ligne indique le partenaire de Frobenius :
    δ₁ : 0 en position j=2 → v₂² est neutre pour ĥ₁
    δ₂ : 0 en position j=3 → v₃² est neutre pour ĥ₂
    δ₃ : 0 en position j=1 → v₁² est neutre pour ĥ₃
  
  MAIS ATTENTION : dans ĥ_k (pas δ_k), le partenaire a coefficient +1 :
    ĥ₁ = v₀² − v₁² + v₂² − v₃²  →  v₂² est ABSORBÉ (+1)
    ĥ₂ = v₀² − v₁² − v₂² + v₃²  →  v₃² est ABSORBÉ (+1)
    ĥ₃ = v₀² + v₁² − v₂² − v₃²  →  v₁² est ABSORBÉ (+1)
  
  Donc dans δ_k = ĥ_k − ĥ₀ :
    δ_k = (partenaire absorbé − ĥ₀) + (rejets)
    δ_k = (v_tau(k)² − Σv_j²) − v_non-tau²
""")

# ═══════════════════════════════════════════════════════════════════
# §6  LE BUDGET SPECTRAL — comment l'excès circule
# ═══════════════════════════════════════════════════════════════════

print("── §6  Le budget spectral ──\n")

print(f"  Écrivons les relations en termes de l'excès E_k = v_k² − v₀²/3 :")
print(f"  (l'écart de chaque v_k² par rapport à l'équipartition)")
print()

# Pour une perturbation v = (v₀, v₁, v₂, v₃) normalisée :
# Excès spectral total
print(f"  Budget sur le locus ||v||²=1 :")
print(f"    ĥ₀ = 1 (invariant de la norme)")
print(f"    ĥ₁ + ĥ₂ + ĥ₃ = 4v₀² − ĥ₀ = 4v₀² − 1  [Walsh]")
print(f"    Σ δ_k = 4v₀² − 4 = −4(1−v₀²) = −4·(v₁²+v₂²+v₃²)")
print()
print(f"  Le pot commun des gaps est TOUJOURS NÉGATIF.")
print(f"  Plus on s'éloigne de v*, plus le pot est négatif.")
print(f"  Le genos répartit ce DÉFICIT entre les 3 splits.")

# Comment le genos répartit le déficit
print(f"\n  Répartition du déficit Σδ_k = −4s² (où s² = v₁²+v₂²+v₃²) :")
print(f"    δ₁ = −2(v₁² + v₃²)    [rejette v₁ et v₃]")
print(f"    δ₂ = −2(v₁² + v₂²)    [rejette v₁ et v₂]")
print(f"    δ₃ = −2(v₂² + v₃²)    [rejette v₂ et v₃]")
print(f"    Vérif : δ₁+δ₂+δ₃ = −4(v₁²+v₂²+v₃²) = −4s² ✓")

print(f"\n  ★ Chaque composante v_k² contribue au déficit de EXACTEMENT")
print(f"    2 des 3 gaps. Elle est « absente » du 3ème (le partenaire τ).")
print(f"    C'est le principe de redistribution croisée du genos :")
print(f"    chaque génération PROTÈGE son partenaire de Frobenius.")

# ═══════════════════════════════════════════════════════════════════
# §7  LE SPECTRAL FLOOR — le plancher de la redistribution
# ═══════════════════════════════════════════════════════════════════

print("\n── §7  Le spectral floor et l'invariant de Minkowski ──")

# η = v₀² − v₁² − v₂² − v₃² (invariant de Minkowski)
# ĥ_k = η + 2v_{τ(k)}²  (spectral floor + excès du partenaire)

print(f"""
  Chaque forme spectrale split se décompose :
  
    ĥ_k = η + 2·v²_τ(k)
  
  où η = v₀² − v₁² − v₂² − v₃² est l'invariant de Minkowski
  et τ(k) est le partenaire de Frobenius de k.
  
  Le « plancher » η est COMMUN aux 3 splits.
  L'excès 2·v²_τ(k) est PROPRE à chaque split.
  
  → ĥ_k > 0 ssi v²_τ(k) > −η/2
  → ĥ_k = 0 (zéro-diviseur) ssi v²_τ(k) = −η/2
  → ĥ_k < 0 (inversion spectrale) ssi v²_τ(k) < −η/2
""")

# Vérifions la décomposition
print(f"  Vérification ĥ_k = η + 2v²_τ(k) :")
tau = {1: 2, 2: 3, 3: 1}  # Frobenius twist

for _ in range(3):
    v = np.random.randn(4)
    v = v / la.norm(v)
    h = h_all(v)
    eta = v[0]**2 - v[1]**2 - v[2]**2 - v[3]**2
    for k in range(1, 4):
        predicted = eta + 2*v[tau[k]]**2
        print(f"    v={np.round(v,3)}: ĥ_{k}={h[k]:.6f}, "
              f"η+2v²_{tau[k]}={predicted:.6f}, "
              f"match={np.isclose(h[k], predicted)}")
    print()

# ═══════════════════════════════════════════════════════════════════
# §8  DYNAMIQUE DE LA PERTURBATION — le paysage spectral
# ═══════════════════════════════════════════════════════════════════

print("── §8  Le paysage spectral : comment les ĥ_k évoluent ──\n")

fig = plt.figure(figsize=(18, 14))
gs = GridSpec(3, 3, figure=fig, hspace=0.35, wspace=0.3)

# Panel 1 : perturbation le long de e₁
ax1 = fig.add_subplot(gs[0, 0])
ts = np.linspace(0, 0.95, 200)
h_vals = np.zeros((200, 4))
for i, t in enumerate(ts):
    v = np.array([np.sqrt(1-t**2), t, 0, 0])
    h_vals[i] = h_all(v)
for k in range(4):
    ax1.plot(ts, h_vals[:, k], label=f'ĥ_{k}', linewidth=2)
ax1.axhline(0, color='gray', linestyle='--', alpha=0.5)
ax1.set_xlabel('t (perturbation le long de e₁)')
ax1.set_ylabel('ĥ_k')
ax1.set_title('Perturbation e₁ = (0,1,0,0)')
ax1.legend(fontsize=8)
ax1.set_ylim(-1.5, 2.5)

# Panel 2 : perturbation le long de e₂
ax2 = fig.add_subplot(gs[0, 1])
for i, t in enumerate(ts):
    v = np.array([np.sqrt(1-t**2), 0, t, 0])
    h_vals[i] = h_all(v)
for k in range(4):
    ax2.plot(ts, h_vals[:, k], label=f'ĥ_{k}', linewidth=2)
ax2.axhline(0, color='gray', linestyle='--', alpha=0.5)
ax2.set_xlabel('t (perturbation le long de e₂)')
ax2.set_title('Perturbation e₂ = (0,0,1,0)')
ax2.legend(fontsize=8)
ax2.set_ylim(-1.5, 2.5)

# Panel 3 : perturbation démocratique
ax3 = fig.add_subplot(gs[0, 2])
ts_demo = np.linspace(0, 0.55, 200)
for i, t in enumerate(ts_demo):
    s2 = t**2
    v0 = np.sqrt(max(0, 1 - 3*s2))
    v = np.array([v0, t, t, t])
    if la.norm(v) > 0:
        v = v / la.norm(v)
    h_vals[i] = h_all(v)
for k in range(4):
    ax3.plot(ts_demo, h_vals[:, k], label=f'ĥ_{k}', linewidth=2)
ax3.axhline(0, color='gray', linestyle='--', alpha=0.5)
ax3.set_xlabel('a (perturbation démocratique)')
ax3.set_title('Démocratique (0,a,a,a)')
ax3.legend(fontsize=8)
ax3.set_ylim(-1.5, 2.5)

# Panel 4 : les gaps δ_k pour perturbation e₁
ax4 = fig.add_subplot(gs[1, 0])
for i, t in enumerate(ts):
    v = np.array([np.sqrt(1-t**2), t, 0, 0])
    d = gaps(v)
    h_vals[i, :3] = d
for k in range(3):
    ax4.plot(ts, h_vals[:, k], label=f'δ_{k+1}', linewidth=2)
ax4.plot(ts, h_vals[:, 0] + h_vals[:, 1] + h_vals[:, 2], 
         'k--', label='Σδ_k', linewidth=1.5)
ax4.set_xlabel('t')
ax4.set_ylabel('δ_k')
ax4.set_title('Gaps spectraux (pert. e₁)')
ax4.legend(fontsize=8)
ax4.axhline(0, color='gray', linestyle='--', alpha=0.3)

# Panel 5 : det(L_k) = ĥ₀·ĥ_k
ax5 = fig.add_subplot(gs[1, 1])
for i, t in enumerate(ts):
    v = np.array([np.sqrt(1-t**2), t, 0, 0])
    h = h_all(v)
    for k in range(4):
        h_vals[i, k] = h[0] * h[k]  # det(L_k)
for k in range(4):
    ax5.plot(ts, h_vals[:, k], label=f'det(L_{k})', linewidth=2)
ax5.axhline(0, color='red', linestyle='--', alpha=0.5)
ax5.set_xlabel('t')
ax5.set_ylabel('det(L_k)')
ax5.set_title('Déterminants (zéro = diviseur)')
ax5.legend(fontsize=8)

# Panel 6 : spectral floor η et excès
ax6 = fig.add_subplot(gs[1, 2])
etas = np.zeros(200)
excess = np.zeros((200, 3))
for i, t in enumerate(ts):
    v = np.array([np.sqrt(1-t**2), t, 0, 0])
    eta = v[0]**2 - v[1]**2 - v[2]**2 - v[3]**2
    etas[i] = eta
    for k in range(3):
        excess[i, k] = 2*v[tau[k+1]]**2
ax6.plot(ts, etas, 'k-', label='η (plancher)', linewidth=2)
for k in range(3):
    ax6.plot(ts, excess[:, k], '--', label=f'2v²_τ({k+1})', linewidth=1.5)
ax6.set_xlabel('t (perturbation e₁)')
ax6.set_ylabel('valeur')
ax6.set_title('Plancher η + excès de Frobenius')
ax6.legend(fontsize=8)

# Panel 7 : asymétrie chirality (δ₁-δ₂, δ₂-δ₃, δ₃-δ₁)
ax7 = fig.add_subplot(gs[2, 0])
theta_range = np.linspace(0, 2*np.pi, 300)
asym_data = np.zeros((300, 3))
t_fixed = 0.4
for i, theta in enumerate(theta_range):
    v = np.array([np.sqrt(1-t_fixed**2), 
                  t_fixed*np.cos(theta), 
                  t_fixed*np.sin(theta)*np.cos(np.pi/4),
                  t_fixed*np.sin(theta)*np.sin(np.pi/4)])
    v = v / la.norm(v)
    d = gaps(v)
    asym_data[i, 0] = d[0] - d[1]
    asym_data[i, 1] = d[1] - d[2]
    asym_data[i, 2] = d[2] - d[0]

ax7.plot(theta_range, asym_data[:, 0], label='δ₁−δ₂', linewidth=1.5)
ax7.plot(theta_range, asym_data[:, 1], label='δ₂−δ₃', linewidth=1.5)
ax7.plot(theta_range, asym_data[:, 2], label='δ₃−δ₁', linewidth=1.5)
ax7.axhline(0, color='gray', linestyle='--', alpha=0.3)
ax7.set_xlabel('θ (direction dans l\'espace imaginaire)')
ax7.set_ylabel('asymétrie')
ax7.set_title('Asymétrie inter-générations (|v_imag|=0.4)')
ax7.legend(fontsize=8)

# Panel 8 : phase diagram — democratic vs non-democratic
ax8 = fig.add_subplot(gs[2, 1])
# Paramétrons par (v₁, v₂) avec v₃=0, v₀=√(1-v₁²-v₂²)
n_grid = 80
v1_range = np.linspace(0, 0.7, n_grid)
v2_range = np.linspace(0, 0.7, n_grid)
max_asym = np.zeros((n_grid, n_grid))
for i, v1 in enumerate(v1_range):
    for j, v2 in enumerate(v2_range):
        if v1**2 + v2**2 >= 1:
            max_asym[j, i] = np.nan
            continue
        v0 = np.sqrt(1 - v1**2 - v2**2)
        v = np.array([v0, v1, v2, 0])
        d = gaps(v)
        # max asymétrie = max |δ_i - δ_j|
        max_asym[j, i] = max(abs(d[0]-d[1]), abs(d[1]-d[2]), abs(d[2]-d[0]))

im = ax8.imshow(max_asym, extent=[0, 0.7, 0, 0.7], origin='lower',
                cmap='magma', aspect='equal')
ax8.set_xlabel('v₁')
ax8.set_ylabel('v₂')
ax8.set_title('Max |δᵢ−δⱼ| (asymétrie, v₃=0)')
plt.colorbar(im, ax=ax8, shrink=0.8)
# Ligne démocratique v₁=v₂
ax8.plot([0, 0.5], [0, 0.5], 'w--', label='v₁=v₂', linewidth=1)
ax8.legend(fontsize=8)

# Panel 9 : le quintique et son contexte
ax9 = fig.add_subplot(gs[2, 2])
u_range = np.linspace(0, 0.5, 300)
P_vals = [P(u) for u in u_range]
ax9.plot(u_range, P_vals, 'b-', linewidth=2, label='P(u)')
ax9.axhline(0, color='gray', linestyle='--', alpha=0.5)
ax9.axvline(1/3, color='red', linestyle=':', alpha=0.5, label='u=1/3 (équateur)')

# Root
u_star = brentq(P, 0, 1/3)
ax9.plot(u_star, 0, 'ro', markersize=10, label=f'u*={u_star:.4f}')
ax9.plot(0, -1, 'ks', markersize=8, label='P(0)=−1 (moteur)')
ax9.set_xlabel('u (fraction imaginaire)')
ax9.set_ylabel('P(u)')
ax9.set_title('Quintique du vide')
ax9.legend(fontsize=8)
ax9.set_xlim(-0.02, 0.5)
ax9.set_ylim(-3, 15)

plt.suptitle('Perturbation du Moteur Immobile & Redistribution par le Genos', 
             fontsize=14, fontweight='bold', y=0.98)
plt.savefig('/home/polycrate/Projets/Numen/research/python/perturbation_genos.png', 
            dpi=150, bbox_inches='tight')
print(f"  [Figure sauvegardée : perturbation_genos.png]")

# ═══════════════════════════════════════════════════════════════════
# §9  LA RÉPONSE AUX PERTURBATIONS : MATRICE DE SUSCEPTIBILITÉ
# ═══════════════════════════════════════════════════════════════════

print("\n── §9  Matrice de susceptibilité (réponse linéaire) ──")

print(f"""
  Au premier ordre en ε² autour de v* = (1,0,0,0) + ε·(0,a₁,a₂,a₃) :
  
  h_k = 1 + eps² · chi_k    où  chi_k = Sum_j (S_H[k,j] - delta_k0) · a_j²
  
  La matrice de susceptibilité χ[k,j] = S_H[k, j+1] (pour k=0..3, j=0..2) :
""")

chi = S_H[:, 1:]
print(f"  χ[k,j] = S_H[k, j+1] :")
for k in range(4):
    print(f"    χ[{k},:] = {chi[k].astype(int)}")

print(f"""
  Interprétation :
    χ[0,:] = [+1, +1, +1] : ĥ₀ est UNIVERSELLEMENT sensible (tout ↑)
    χ[1,:] = [−1, +1, −1] : ĥ₁ est sensible à v₂² (Frobenius)
    χ[2,:] = [−1, −1, +1] : ĥ₂ est sensible à v₃² (Frobenius)
    χ[3,:] = [+1, −1, −1] : ĥ₃ est sensible à v₁² (Frobenius)
  
  La susceptibilité CROISÉE : chaque split répond au voisin de Frobenius.
  La susceptibilité DIRECTE : chaque split RÉSISTE à sa propre composante.
""")

# Valeurs propres de la susceptibilité imaginaire
chi_imag = chi[1:, :]  # 3×3
print(f"  Susceptibilité imaginaire χ_imag = χ[1:,:] :")
print(f"    {chi_imag.astype(int)}")
eigvals_chi = la.eigvals(chi_imag)
print(f"  Valeurs propres : {np.round(eigvals_chi, 4)}")
print(f"  → Mode démocratique : λ = {eigvals_chi[np.argmin(np.abs(eigvals_chi - (-1)))]:.4f} (a₁=a₂=a₃)")
print(f"  → Modes de brisure :  λ = {sorted(eigvals_chi, key=lambda x: abs(x))}")

# ═══════════════════════════════════════════════════════════════════
# §10  THÉORÈME DE REDISTRIBUTION
# ═══════════════════════════════════════════════════════════════════

print("\n── §10 Le Théorème de Redistribution du Genos ──")

print(f"""
  ╔══════════════════════════════════════════════════════════════════╗
  ║  THÉORÈME (Redistribution par le Genos)                        ║
  ║                                                                ║
  ║  Pour toute perturbation v = (v₀, v₁, v₂, v₃) du moteur      ║
  ║  immobile v* = (1,0,0,0) :                                    ║
  ║                                                                ║
  ║  1. CONSERVATION :                                             ║
  ║     Σ ĥ_k = 4v₀²  (l'énergie totale suit le scalaire)        ║
  ║                                                                ║
  ║  2. DÉCOMPOSITION STRUCTURELLE :                               ║
  ║     ĥ_k = η + 2·v²_τ(k)   pour k = 1,2,3                    ║
  ║     où η = v₀²−v₁²−v₂²−v₃² (invariant de Minkowski)         ║
  ║     et τ : 1→2→3→1 est le twist de Frobenius                  ║
  ║                                                                ║
  ║  3. REDISTRIBUTION CROISÉE :                                   ║
  ║     Chaque algèbre split A_k absorbe l'excès de v²_τ(k)       ║
  ║     (la composante du VOISIN) et rejette les deux autres.      ║
  ║                                                                ║
  ║  4. PROTECTION DE FROBENIUS :                                  ║
  ║     δ_k ne dépend PAS de v²_τ(k). La composante partenaire    ║
  ║     est « invisible » au gap spectral de son protecteur.       ║
  ║                                                                ║
  ║  5. ÉQUILIBRE DÉMOCRATIQUE :                                   ║
  ║     ĥ₁=ĥ₂=ĥ₃  ⟺  v₁²=v₂²=v₃²  (magnitudes égales)        ║
  ║     Le seul équilibre à 3 voies est la démocratie spectrale.   ║
  ║                                                                ║
  ║  6. ZÉRO-DIVISEUR :                                            ║
  ║     ĥ_k = 0  ⟺  v²_τ(k) = −η/2                             ║
  ║     Le zéro-diviseur apparaît quand le partenaire Frobenius    ║
  ║     compense exactement le plancher de Minkowski.              ║
  ╚══════════════════════════════════════════════════════════════════╝
""")

# ═══════════════════════════════════════════════════════════════════
# §11  RÉSUMÉ PHYSIQUE
# ═══════════════════════════════════════════════════════════════════

print("── §11 Résumé : le moteur et sa perturbation ──")
print(f"""
  Le moteur immobile v* = (1,0,0,0) = [[+1]] projeté en 4D :
  
  AVANT la perturbation :
  • 4 algèbres identiques, pas de structure interne
  • ĥ₀ = ĥ₁ = ĥ₂ = ĥ₃ = 1
  • Pas de chirality visible (δ_k = 0)
  
  LA PERTURBATION (v₁, v₂, v₃ ≠ 0) :
  • Crée un DÉFICIT spectral total Σδ_k = −4(v₁²+v₂²+v₃²)
  • Ce déficit est un « impôt » : il est toujours négatif
  • Plus on s'éloigne du moteur, plus l'impôt est lourd
  
  LA REDISTRIBUTION PAR LE GENOS :
  • Le twist τ : 1→2→3→1 distribue l'impôt de manière CROISÉE
  • Chaque algèbre A_k est « protégée » par le partenaire τ(k)
  • L'excès v²_τ(k) COMPENSE partiellement l'impôt sur ĥ_k
  • Le plancher commun η fournit la base, le Frobenius le différentiel
  
  L'ÉQUILIBRE :
  • Démocratique : v₁²=v₂²=v₃² → tous les splits subissent le même impôt
  • Le quintique P(u) sélectionne la fraction u* ≈ 2.76% 
    comme le point d'équilibre distingué du vide démocratique
  • À u*, la perturbation par rapport au moteur est minime (~17°)
    → le vide est un MURMURE du moteur immobile
""")
