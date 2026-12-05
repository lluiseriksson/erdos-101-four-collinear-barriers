# Erdos Problem 101: Planar Incidence Bounds, Cubic B\'ezout Splitting, & Hypergrid Subconfigurations

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20Pure%20Constructive-blue)]()
[![Zero-Float Exact Z/Q](https://img.shields.io/badge/Arithmetic-Zero%20Float%20Exact%20%E2%84%A4%2F%E2%84%9A-teal)]()
[![Pytest](https://img.shields.io/badge/Pytest-65%2F65%20Passed-brightgreen)]()

Constructive Lean 4.36.0 formalization (`Init`-only) and AST-pure zero-float exact verification suite for **Erdős Problem 101**: bounding and structuring 4-point collinear line configurations with no 5 collinear points.

## Core Contributions

1. **Planar Transitivity & Cubic B\'ezout Non-4-Collinearity (`collinear_trans`, `cubic_vanish_of_four`):** Pure constructive proofs in `Int` that planar collinearity is transitive and any univariate integer cubic vanishing at 4 ordered points vanishes identically (barring irreducible cubics from carrying 4-point lines).
2. **Constructive List Cauchy–Schwarz & $C_4$-Free Incidence Bound (`list_cauchy_schwarz`, `four_rich_lines_twelve_le`):** Proves $\bigl(\sum d_j\bigr)^2 \le L \sum d_j^2$ over `List Nat` with zero real numbers or `Classical.choice`, deriving both $I^2 \le L(P(P-1)+I)$ and $12 L \le P(P-1)$.
3. **Certified $\mathbb{Z}^2$ Hypergrid & Transversal Families (`C04`–`C09`, `decide` in Lean):**
   - Complete 5-line arrangement: $n=10, L_4=5, L_3=0, L_2=15$.
   - $4 \times 4$ grid: $n=16, L_4=10$ (Lean `decide` certified).
   - $5 \times 5 \setminus \mathrm{Diag}$: $n=20, L_4=15$ (Lean `decide` certified).
   - Faithful $\mathbb{Z}^2$ projection of $\{0,1,2,3\}^3$: $n=64, L_4=76$ with $\max\text{col}=4$ (`no5`).
   - Strictly convex sphere $x^2+y^2+z^2=14$ projection ($48$ points, $\max\text{col}=2$) vs $\mathrm{PG}(2,3)$ over $\mathbb{F}_3$ ($13$ points, $13$ lines, $100\%$ saturation).

## Verification

```powershell
C:\Users\lluis\.elan\bin\lean.exe -DwarningAsError=true lean\Erdos101FourCollinear.lean
C:\Users\lluis\tools\venv\Scripts\python.exe scripts\verify_erdos101.py
C:\Users\lluis\tools\venv\Scripts\pytest.exe -q tests\test_adversarial.py
C:\Users\lluis\tools\tectonic\tectonic.exe --keep-logs paper\main.tex
```
