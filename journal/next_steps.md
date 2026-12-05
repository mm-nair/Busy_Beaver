# Promising Next Steps (For Subsequent Research Sessions)

Across Sessions 1 and 2, `formal/Holdout623/` (12 modules, 90 `#print axioms`-audited theorems) has established:
- Complete elimination of Halt Type I and 5-branch `EvenState` acceleration (`StateInvariant.lean`, `Parity.lean`), plus blank-tape equivalence and acceleration for Sibling **#568** (`Sibling568.lean`) and exact portal target theorems for **#746** and **#644** (`RelatedCryptids.lean`);
- Global single-layer `{-1, +1, +3}`-ternary elimination of `evalA` (`drainBSingle_eq_drainB`), exact zero-underflow reserve `minA`, sharp double-extremal digit-sum bounds (`3b ≤ psi b ≤ 3b + 4m`), and parity-sector injectivity (`SingleLayer.lean`);
- Harmless-underflow survival infinitely far beyond `2b ≤ 7 · 3^a` (`drainB_harmlessB`), post-underflow self-healing into `6x₁ + 6 ≤ d₁` (`drainBEven_post_underflow_safe`), impossibility of consecutive underflows (`evenNext_no_consecutive_underflows`), an invariant framework permitting harmless underflows (`isDoesNotHalt_of_invariant_allowing_underflow`), and an infinite sequence of global Garden-of-Eden halting states (`Underflow.lean`);
- Fuel-free Era-Return acceleration (`eraNext`, `is_valid_era_acceleration`), mass-shear `(M, d) = (4x + d, d)` projective bounds, turnaround `d % 2` alternation (`eraNext_turnaround_parity_flip`), and the exact distinction between the 2-branch ternary-Möbius projective limit (exponential $\Theta(3^{-r})$ cylinder decay) and Euclidean continued fractions (`Era.lean`);
- Index-8 2-adic sublattice congruence (`theta_mod_four_law`), global backward in-degree $\le 2$ across `d' < 6x' + 6` (`evenNext_unique_predecessor_per_cone_of_lt`), and universal 2D modular surjectivity ruling out all pure modular/profinite partitions (`evenNext_surjective_mod2D`, `Valuation.lean`).

Below are the highest-leverage mathematical directions for Session 3, taking full account of the proved modular obstruction (`FAIL-006`) and ternary-Möbius structure (`FAIL-007`):

---

## 1. Backward Halting-Basin Measure & Stateful Asynchronous Transducer Separation

Because `evenNext_surjective_mod2D` (`Valuation.lean`) proves that **no** pure modular or profinite partition of `EvenState` can exclude $\mathcal{H}_1$, while `evenNext_unique_predecessor_per_cone_of_lt` (`Valuation.lean`) and `infinite_garden_of_eden_halting_sequence` (`Underflow.lean`) prove strong **Archimedean backward sparsity** (global in-degree $\le 2$ across $d' < 6x' + 6$ with natural density $\le 1/3$ per branch):
- Investigate whether the full backward halting basin $\mathcal{B}_\infty = \bigcup_{k \ge 0} \mathrm{evenNext}^{-k}(\mathcal{H}_1)$ admits an explicit **stateful asynchronous (2-head) or prefix-automaton over-approximation** comparing unary reserve $\alpha$ against base-3 word structure of $\beta$ (`drainBSingle`).
- Crucially, use `isDoesNotHalt_of_invariant_allowing_underflow` (`Underflow.lean`): any candidate forward invariant $I \subseteq \mathrm{EvenState}$ **need not forbid underflows** (`α < minA β`); whenever an underflow survives, `drainBEven_post_underflow_safe` resets the trajectory into the deep cone $6x_1 + 6 \le d_1$, so $I$ only needs to exclude direct 1-step hits on $2k + 1 = 3^a(6q + 1)$!

## 2. Ternary-Möbius Semigroup Word Geometry & Rational Discrepancy Along `eraNext`

By `Era.lean`, each zero-underflow era of $r$ cascades + 1 turnaround acts projectively on $w = d / M$ by the matrix
$$A_r = \begin{pmatrix} 3^r & 0 \\ 0 & 1 \end{pmatrix} \begin{pmatrix} -3 & 3 \\ 3 & 1 \end{pmatrix} = \begin{pmatrix} -3^{r+1} & 3^{r+1} \\ 3 & 1 \end{pmatrix} \in M_2(\mathbb{Z}), \qquad \det(A_r) = -4 \cdot 3^{r+1},$$
coupled with bounded additive digit-sum perturbations $(\theta, \mathrm{roundsL})$ satisfying `theta_mod_four_law`.
- Notice $\det(A_r) = -4 \cdot 3^{r+1}$ is pure $\{2, 3\}$-smooth! Unlike Euclidean continued fractions ($\det = \pm 1$), a product $A_{r_k} \cdots A_{r_1}$ has determinant $(-4)^k 3^{\sum (r_j + 1)}$, aligning directly with the 2-adic (`M = 4x + d`) and 3-adic (`3^r`) scales of `(M, d)`.
- Analyze how the affine digit-sum perturbations accumulate in the mixed $(2, 3)$-adic / Archimedean height of $(M_k, d_k)$ across eras (`eraNext`), testing whether $\{2, 3\}$-adic valuation tracking of $M_k - 2d_k$ (`= 4x_k - d_k`) along `eraNext` explains why small $|2x_t - d_t| / M_t$ visits still miss exact $3^a(6q + 1)$ halting fibers (`CONJ-008` / `CONJ-011`).

## 3. Remaining BB(6) Shielded Single-Base Exponential Cascades (`Hardness.lean`)

Apply the `RelatedCryptids.lean` template (used on `#746` and `#644`) to formalize exact sparse halting target sets and parity/reload shields for the remaining `Hardness.lean` cascade holdouts:
- **`#693`** (`1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD`): diagonal-drain parity-hub cascade closest in structure to `#623`.
- **`#153`** (`1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD`) and **`#614`** (`1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB`).
