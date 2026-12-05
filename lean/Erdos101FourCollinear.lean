/-
  Erdos Problem 101: Planar Four-Point Line Incidence, Cubic Bezout
  Non-Collinearity, Exact List Cauchy-Schwarz, & Pair-Counting Barriers

  Pure constructive Lean 4.36.0 (`Init` only: zero Mathlib, zero sorry,
  zero Classical.choice, zero grind, `-DwarningAsError=true`).
-/

namespace Erdos101FourCollinear

/-! ## 1. Planar Integer Vector & Determinant Collinearity Algebra -/

/-- Integer lattice point in `ℤ²`. -/
abbrev Pt := Int × Int

/-- 2D cross-product / signed area doubled: `(u.1 * v.2 - u.2 * v.1)`. -/
def cross (u v : Pt) : Int :=
  u.1 * v.2 - u.2 * v.1

/-- Difference vector `q - p`. -/
def subPt (q p : Pt) : Pt :=
  (q.1 - p.1, q.2 - p.2)

/-- Exact planar collinearity predicate in `ℤ²`: `cross (q - p) (r - p) = 0`. -/
def collinear (p q r : Pt) : Prop :=
  cross (subPt q p) (subPt r p) = 0

instance (p q r : Pt) : Decidable (collinear p q r) :=
  inferInstanceAs (Decidable (_ = (0 : Int)))

/-- Constructive `Nat` left cancellation for `≤` (`0` Classical.choice). -/
theorem le_of_mul_le_mul_left_pure {m a b : Nat} (hm : 0 < m) (h : m * a ≤ m * b) : a ≤ b :=
  match Nat.lt_or_ge b a with
  | Or.inl hba =>
      have hlt : m * b < m * a := Nat.mul_lt_mul_of_pos_left hba hm
      False.elim (Nat.not_le_of_gt hlt h)
  | Or.inr hab => hab

/-- Constructive `Int` zero-product cancellation: if `a ≠ 0` and `a * b = 0`, then `b = 0`. -/
theorem int_eq_zero_of_mul_left {a b : Int} (ha : a ≠ 0) (hab : a * b = 0) : b = 0 := by
  cases Int.mul_eq_zero.mp hab with
  | inl ha0 => exact False.elim (ha ha0)
  | inr hb0 => exact hb0

theorem int_eq_zero_of_mul_right {a b : Int} (hb : b ≠ 0) (hab : a * b = 0) : a = 0 := by
  cases Int.mul_eq_zero.mp hab with
  | inl ha0 => exact ha0
  | inr hb0 => exact False.elim (hb hb0)

theorem pt_neq_coords {p q : Pt} (h : p ≠ q) : q.1 - p.1 ≠ 0 ∨ q.2 - p.2 ≠ 0 := by
  match decEq (q.1 - p.1) 0 with
  | isFalse hne => exact Or.inl hne
  | isTrue hx =>
      match decEq (q.2 - p.2) 0 with
      | isFalse hy => exact Or.inr hy
      | isTrue hy =>
          have h1 : p.1 = q.1 := by omega
          have h2 : p.2 = q.2 := by omega
          have heq : p = q := by
            cases p; cases q
            simp only [Prod.mk.injEq] at *
            exact ⟨h1, h2⟩
          exact False.elim (h heq)

theorem cross_self (u : Pt) : cross u u = 0 := by
  unfold cross
  rw [Int.mul_comm u.1 u.2]
  exact Int.sub_self _

theorem cross_antisymm (u v : Pt) : cross u v = - cross v u := by
  unfold cross
  rw [Int.mul_comm u.1 v.2, Int.mul_comm u.2 v.1]
  omega

theorem collinear_refl_left (p r : Pt) : collinear p p r := by
  unfold collinear subPt cross
  have h1 : p.1 - p.1 = 0 := Int.sub_self p.1
  have h2 : p.2 - p.2 = 0 := Int.sub_self p.2
  rw [h1, h2, Int.zero_mul, Int.zero_mul, Int.sub_self]

theorem collinear_refl_right (p q : Pt) : collinear p q q := by
  unfold collinear subPt
  exact cross_self _

theorem collinear_swap23 {p q r : Pt} (h : collinear p q r) : collinear p r q := by
  unfold collinear at *
  rw [cross_antisymm, h]
  rfl

theorem collinear_swap12 {p q r : Pt} (h : collinear p q r) : collinear q p r := by
  unfold collinear subPt cross at *
  dsimp only at *
  let dx := q.1 - p.1
  let dy := q.2 - p.2
  let rx := r.1 - p.1
  let ry := r.2 - p.2
  have eq0 : dx * ry - dy * rx = 0 := h
  have hpq1 : p.1 - q.1 = -dx := by show p.1 - q.1 = -(q.1 - p.1); omega
  have hpq2 : p.2 - q.2 = -dy := by show p.2 - q.2 = -(q.2 - p.2); omega
  have hrq1 : r.1 - q.1 = rx - dx := by show r.1 - q.1 = (r.1 - p.1) - (q.1 - p.1); omega
  have hrq2 : r.2 - q.2 = ry - dy := by show r.2 - q.2 = (r.2 - p.2) - (q.2 - p.2); omega
  change (p.1 - q.1) * (r.2 - q.2) - (p.2 - q.2) * (r.1 - q.1) = 0
  rw [hpq1, hpq2, hrq1, hrq2]
  have hid : -dx * (ry - dy) - -dy * (rx - dx) = -(dx * ry - dy * rx) := by
    rw [Int.neg_mul, Int.neg_mul, Int.mul_sub dx ry dy, Int.mul_sub dy rx dx]
    have hc : dx * dy = dy * dx := Int.mul_comm dx dy
    omega
  rw [hid, eq0]
  rfl

/-- Transitivity of planar collinearity: if `p ≠ q`, `collinear p q r`, and `collinear p q s`, then `collinear p r s`. -/
theorem collinear_trans {p q r s : Pt} (hpq : p ≠ q)
    (h1 : collinear p q r) (h2 : collinear p q s) : collinear p r s := by
  unfold collinear subPt cross at *
  dsimp only at *
  let dx := q.1 - p.1
  let dy := q.2 - p.2
  let rx := r.1 - p.1
  let ry := r.2 - p.2
  let sx := s.1 - p.1
  let sy := s.2 - p.2
  have eq1 : dx * ry = dy * rx := Int.sub_eq_zero.mp h1
  have eq2 : dx * sy = dy * sx := Int.sub_eq_zero.mp h2
  have mul_dx : dx * (rx * sy - ry * sx) = 0 := by
    calc dx * (rx * sy - ry * sx)
        = rx * (dx * sy) - ry * (dx * sx) := by
            rw [Int.mul_sub, Int.mul_left_comm dx rx sy, Int.mul_left_comm dx ry sx]
      _ = rx * (dy * sx) - ry * (dx * sx) := by rw [eq2]
      _ = (dy * rx) * sx - (dx * ry) * sx := by
            have h1' : rx * (dy * sx) = (dy * rx) * sx := by ac_rfl
            have h2' : ry * (dx * sx) = (dx * ry) * sx := by ac_rfl
            rw [h1', h2']
      _ = (dx * ry) * sx - (dx * ry) * sx := by rw [eq1]
      _ = 0 := Int.sub_self _
  have mul_dy : dy * (rx * sy - ry * sx) = 0 := by
    calc dy * (rx * sy - ry * sx)
        = (dy * rx) * sy - (dy * sx) * ry := by
            have h1' : dy * (rx * sy - ry * sx) = dy * (rx * sy) - dy * (ry * sx) := Int.mul_sub _ _ _
            have h2' : dy * (rx * sy) = (dy * rx) * sy := by ac_rfl
            have h3' : dy * (ry * sx) = (dy * sx) * ry := by ac_rfl
            rw [h1', h2', h3']
      _ = (dx * ry) * sy - (dx * sy) * ry := by rw [eq1, eq2]
      _ = dx * (ry * sy) - dx * (ry * sy) := by
            have h1' : (dx * ry) * sy = dx * (ry * sy) := by ac_rfl
            have h2' : (dx * sy) * ry = dx * (ry * sy) := by ac_rfl
            rw [h1', h2']
      _ = 0 := Int.sub_self _
  cases pt_neq_coords hpq with
  | inl hdx => exact int_eq_zero_of_mul_left hdx mul_dx
  | inr hdy => exact int_eq_zero_of_mul_left hdy mul_dy

/-! ## 2. Cubic Bezout Root-Vanishing Theorem Along Integer Lines -/

/-- Evaluation of univariate integer cubic `a*t^3 + b*t^2 + c*t + d`. -/
def evalCubic (a b c d t : Int) : Int :=
  ((a * t + b) * t + c) * t + d

/-- Evaluation of univariate integer quadratic `a*t^2 + b*t + c`. -/
def evalQuad (a b c t : Int) : Int :=
  (a * t + b) * t + c

/-- Constructive linear root theorem: if `a * t0 + b = 0 = a * t1 + b` and `t0 < t1`, then `a = 0 ∧ b = 0`. -/
theorem linear_vanish_of_two {a b t0 t1 : Int} (hlt : t0 < t1)
    (h0 : a * t0 + b = 0) (h1 : a * t1 + b = 0) : a = 0 ∧ b = 0 := by
  have hdiff : a * (t1 - t0) = 0 := by
    rw [Int.mul_sub]
    omega
  have hne : t1 - t0 ≠ 0 := by omega
  have ha : a = 0 := int_eq_zero_of_mul_right hne hdiff
  subst ha
  simp only [Int.zero_mul, Int.zero_add] at h0
  exact ⟨rfl, h0⟩

theorem quad_diff_identity (a b c u v : Int) :
    (a * (u + v) + b) * (u - v) = evalQuad a b c u - evalQuad a b c v := by
  unfold evalQuad
  rw [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_sub]
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  have h1 : a * u * v = a * v * u := by ac_rfl
  omega

/-- Quadratic Bezout Lemma: an integer quadratic vanishing at 3 ordered points vanishes identically. -/
theorem quad_vanish_of_three {a b c t0 t1 t2 : Int}
    (h01 : t0 < t1) (h12 : t1 < t2)
    (e0 : evalQuad a b c t0 = 0)
    (e1 : evalQuad a b c t1 = 0)
    (e2 : evalQuad a b c t2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have eq_q1 : (a * (t1 + t0) + b) * (t1 - t0) = 0 := by
    rw [quad_diff_identity a b c t1 t0, e1, e0]
    rfl
  have eq_q2 : (a * (t2 + t1) + b) * (t2 - t1) = 0 := by
    rw [quad_diff_identity a b c t2 t1, e2, e1]
    rfl
  have h10_ne : t1 - t0 ≠ 0 := by omega
  have h21_ne : t2 - t1 ≠ 0 := by omega
  have lin1 : a * (t1 + t0) + b = 0 := int_eq_zero_of_mul_right h10_ne eq_q1
  have lin2 : a * (t2 + t1) + b = 0 := int_eq_zero_of_mul_right h21_ne eq_q2
  have hlt_sum : t1 + t0 < t2 + t1 := by omega
  rcases linear_vanish_of_two hlt_sum lin1 lin2 with ⟨ha, hb⟩
  subst ha hb
  unfold evalQuad at e0
  simp only [Int.zero_mul, Int.zero_add] at e0
  exact ⟨rfl, rfl, e0⟩

theorem cubic_diff_identity (a b c d u v : Int) :
    (u - v) * (a * (u * u + u * v + v * v) + b * (u + v) + c)
    = evalCubic a b c d u - evalCubic a b c d v := by
  unfold evalCubic
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul]
  have h1 : u * (a * (u * v)) = v * (a * (u * u)) := by ac_rfl
  have h2 : u * (a * (v * v)) = v * (a * (u * v)) := by ac_rfl
  have h3 : u * (b * v) = v * (b * u) := by ac_rfl
  have ha1 : a * u * u * u = u * (a * (u * u)) := by ac_rfl
  have ha2 : a * v * v * v = v * (a * (v * v)) := by ac_rfl
  have hb1 : b * u * u = u * (b * u) := by ac_rfl
  have hb2 : b * v * v = v * (b * v) := by ac_rfl
  have hc1 : c * u = u * c := by ac_rfl
  have hc2 : c * v = v * c := by ac_rfl
  omega

theorem evalQuad_shifted (a b c t0 t : Int) :
    evalQuad a (a * t0 + b) (a * (t0 * t0) + b * t0 + c) t
    = a * (t * t + t * t0 + t0 * t0) + b * (t + t0) + c := by
  unfold evalQuad
  simp only [Int.mul_add, Int.add_mul]
  have h1 : a * t * t = a * (t * t) := by ac_rfl
  have h2 : a * t0 * t = a * (t * t0) := by ac_rfl
  omega

/-- Cubic Bezout / Line-Splitting Lemma: an integer cubic vanishing at 4 distinct points vanishes identically. -/
theorem cubic_vanish_of_four {a b c d t0 t1 t2 t3 : Int}
    (h01 : t0 < t1) (h12 : t1 < t2) (h23 : t2 < t3)
    (e0 : evalCubic a b c d t0 = 0)
    (e1 : evalCubic a b c d t1 = 0)
    (e2 : evalCubic a b c d t2 = 0)
    (e3 : evalCubic a b c d t3 = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have q1 : evalQuad a (a * t0 + b) (a * (t0 * t0) + b * t0 + c) t1 = 0 := by
    rw [evalQuad_shifted]
    have hm := cubic_diff_identity a b c d t1 t0
    rw [e1, e0] at hm
    exact int_eq_zero_of_mul_left (by omega : t1 - t0 ≠ 0) hm
  have q2 : evalQuad a (a * t0 + b) (a * (t0 * t0) + b * t0 + c) t2 = 0 := by
    rw [evalQuad_shifted]
    have hm := cubic_diff_identity a b c d t2 t0
    rw [e2, e0] at hm
    exact int_eq_zero_of_mul_left (by omega : t2 - t0 ≠ 0) hm
  have q3 : evalQuad a (a * t0 + b) (a * (t0 * t0) + b * t0 + c) t3 = 0 := by
    rw [evalQuad_shifted]
    have hm := cubic_diff_identity a b c d t3 t0
    rw [e3, e0] at hm
    exact int_eq_zero_of_mul_left (by omega : t3 - t0 ≠ 0) hm
  rcases quad_vanish_of_three h12 h23 q1 q2 q3 with ⟨ha, hb', hc'⟩
  subst ha
  simp only [Int.zero_mul, Int.zero_add] at hb' hc'
  subst hb'
  simp only [Int.zero_mul, Int.zero_add] at hc'
  subst hc'
  unfold evalCubic at e0
  simp only [Int.zero_mul, Int.zero_add] at e0
  exact ⟨rfl, rfl, rfl, e0⟩

/-- No cubic curve can contain 4 collinear points unless its restriction along the line vanishes for ALL `t`. -/
theorem cubic_contains_line_of_four_collinear {a b c d t0 t1 t2 t3 : Int}
    (h01 : t0 < t1) (h12 : t1 < t2) (h23 : t2 < t3)
    (e0 : evalCubic a b c d t0 = 0)
    (e1 : evalCubic a b c d t1 = 0)
    (e2 : evalCubic a b c d t2 = 0)
    (e3 : evalCubic a b c d t3 = 0) :
    ∀ t : Int, evalCubic a b c d t = 0 := by
  rcases cubic_vanish_of_four h01 h12 h23 e0 e1 e2 e3 with ⟨ha, hb, hc, hd⟩
  subst ha hb hc hd
  intro t
  unfold evalCubic
  rw [Int.zero_mul, Int.zero_add, Int.zero_mul, Int.zero_add, Int.zero_mul, Int.zero_add]

/-! ## 3. Hypergrid `{0,1,2,3}^d` No-5-Collinear Principle -/

/-- An arithmetic progression of length 5 inside `[0, 3]` must have zero step size. -/
theorem five_ap_in_range_four_degenerate {a d : Int}
    (h0_lo : 0 ≤ a) (h0_hi : a ≤ 3)
    (h4_lo : 0 ≤ a + 4 * d) (h4_hi : a + 4 * d ≤ 3) : d = 0 := by
  omega

/-- General bounded-cube barrier: 5 equally spaced lattice vectors inside `[0, 3]` coincide on every coordinate. -/
theorem five_collinear_lattice_coord_const {x0 d : Int}
    (h0_lo : 0 ≤ x0) (h0_hi : x0 ≤ 3)
    (h4_lo : 0 ≤ x0 + 4 * d) (h4_hi : x0 + 4 * d ≤ 3) :
    x0 + d = x0 ∧ x0 + 2 * d = x0 ∧ x0 + 3 * d = x0 ∧ x0 + 4 * d = x0 := by
  have hd : d = 0 := five_ap_in_range_four_degenerate h0_lo h0_hi h4_lo h4_hi
  rw [hd, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.add_zero]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 4. Constructive List Cauchy-Schwarz & Pair-Counting Incidence Bounds -/

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sumSq : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sumSq xs

def sumPairsTwice : List Nat → Nat
  | [] => 0
  | d :: ds => d * (d - 1) + sumPairsTwice ds

theorem sq_diff_add_two_mul (x y : Nat) (hy : x ≤ y) :
    x * x + y * y = 2 * x * y + (y - x) * (y - x) := by
  let k := y - x
  have hy_eq : y = x + k := (Nat.add_sub_of_le hy).symm
  rw [hy_eq]
  simp only [Nat.mul_add, Nat.add_mul]
  have h1 : 2 * x * x = x * x + x * x := by rw [Nat.mul_assoc, Nat.two_mul]
  have h2 : 2 * x * k = x * k + k * x := by
    calc 2 * x * k = 2 * (x * k) := Nat.mul_assoc _ _ _
      _ = x * k + x * k := Nat.two_mul _
      _ = x * k + k * x := by rw [Nat.mul_comm x k]
  have hk_eq : x + k - x = k := by show x + (y - x) - x = y - x; omega
  rw [hk_eq, h1, h2]
  omega

theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  match Nat.lt_or_ge a b with
  | Or.inl hab =>
      rw [sq_diff_add_two_mul a b (Nat.le_of_lt hab)]
      exact Nat.le_add_right _ _
  | Or.inr hba =>
      rw [Nat.add_comm (a * a) (b * b), sq_diff_add_two_mul b a hba]
      have hcomm : 2 * b * a = 2 * a * b := by ac_rfl
      rw [hcomm]
      exact Nat.le_add_right _ _

/-- Pure constructive Cauchy-Schwarz inequality over `List Nat`: `(sumList l)^2 ≤ l.length * sumSq l`. -/
theorem list_cauchy_schwarz : ∀ l : List Nat, sumList l * sumList l ≤ l.length * sumSq l
  | [] => by simp [sumList, sumSq]
  | x :: xs => by
      have ih : sumList xs * sumList xs ≤ xs.length * sumSq xs := list_cauchy_schwarz xs
      cases hlen : xs.length with
      | zero =>
          have hxs : xs = [] := List.eq_nil_of_length_eq_zero hlen
          subst hxs
          simp [sumList, sumSq]
      | succ k =>
          have hm_pos : 0 < xs.length := by rw [hlen]; exact Nat.succ_pos k
          let m := xs.length
          let S := sumList xs
          let Q := sumSq xs
          have h2mxS : 2 * (m * x) * S ≤ (m * x) * (m * x) + S * S :=
            two_mul_le_sq_add_sq (m * x) S
          have hStep1 : m * ((x + S) * (x + S)) ≤ m * ((m + 1) * (x * x)) + (m + 1) * (S * S) := by
            have hL : m * ((x + S) * (x + S)) = m * (x * x) + 2 * (m * x) * S + m * (S * S) := by
              simp only [Nat.mul_add, Nat.add_mul]
              have hc1 : m * (x * S) = m * x * S := by ac_rfl
              have hc2 : m * (S * x) = m * x * S := by ac_rfl
              have h2 : 2 * (m * x) * S = m * x * S + m * x * S := by
                rw [Nat.mul_assoc 2 (m * x) S, Nat.two_mul]
              rw [hc1, hc2, h2]
              omega
            have hR : m * ((m + 1) * (x * x)) + (m + 1) * (S * S)
                = m * (x * x) + (m * x) * (m * x) + S * S + m * (S * S) := by
              simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
              have hmx2 : m * (m * (x * x)) = (m * x) * (m * x) := by ac_rfl
              have hm1 : m * (x * x) = x * x * m := Nat.mul_comm _ _
              omega
            rw [hL, hR]
            omega
          have hStep2 : (m + 1) * (S * S) ≤ m * ((m + 1) * Q) := by
            have hih' : S * S ≤ m * Q := ih
            calc (m + 1) * (S * S) ≤ (m + 1) * (m * Q) := Nat.mul_le_mul_left (m + 1) hih'
              _ = m * ((m + 1) * Q) := by ac_rfl
          have hMul : m * ((x + S) * (x + S)) ≤ m * ((m + 1) * (x * x + Q)) := by
            rw [Nat.mul_add (m + 1) (x * x) Q, Nat.mul_add m]
            exact Nat.le_trans hStep1 (Nat.add_le_add_left hStep2 _)
          have hRes := le_of_mul_le_mul_left_pure hm_pos hMul
          show (x + sumList xs) * (x + sumList xs) ≤ (xs.length + 1) * (x * x + sumSq xs)
          exact hRes

/-- Identity `sumSq ds = sumPairsTwice ds + sumList ds`. -/
theorem sumSq_eq_sumPairsTwice_add_sumList :
    ∀ ds : List Nat, sumSq ds = sumPairsTwice ds + sumList ds
  | [] => rfl
  | d :: ds => by
      have ih := sumSq_eq_sumPairsTwice_add_sumList ds
      unfold sumSq sumPairsTwice sumList
      have hd : d * d = d * (d - 1) + d := by
        cases d with
        | zero => simp
        | succ k => rw [Nat.succ_sub_one, Nat.mul_succ]
      omega

/-- Exact `Erdos101.R1...H2` 4-point line pair-counting ceiling: `12 * L ≤ n * (n - 1)` when `L` lines share disjoint 6-pairs. -/
theorem twelve_mul_lines_le_of_six_pairs {L n : Nat}
    (h : 6 * L ≤ n * (n - 1) / 2) : 12 * L ≤ n * (n - 1) := by
  have h1 : 2 * (6 * L) ≤ 2 * (n * (n - 1) / 2) := Nat.mul_le_mul_left 2 h
  have h2 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
  omega

/-- Ray multiplicity degree-to-lines ceiling (`Erdos101` star bundle step): `3 * D_sum ≤ n * (n - 1)` and `4 * L ≤ D_sum` implies `12 * L ≤ n * (n - 1)`. -/
theorem twelve_mul_lines_le_of_ray_deg {L D_sum n : Nat}
    (h1 : 4 * L ≤ D_sum) (h2 : 3 * D_sum ≤ n * (n - 1)) : 12 * L ≤ n * (n - 1) := by
  have h3 : 3 * (4 * L) ≤ 3 * D_sum := Nat.mul_le_mul_left 3 h1
  omega

/-- Constructive Kővári–Sós–Turán / Bipartite `C4`-Free Incidence Ceiling (`I^2 ≤ L * (P*(P-1) + I)`). -/
theorem bipartite_c4_free_incidence_bound {L P : Nat} (ds : List Nat)
    (hlen : ds.length = L)
    (hcap : sumPairsTwice ds ≤ P * (P - 1)) :
    sumList ds * sumList ds ≤ L * (P * (P - 1) + sumList ds) := by
  have hcs := list_cauchy_schwarz ds
  rw [hlen, sumSq_eq_sumPairsTwice_add_sumList] at hcs
  exact Nat.le_trans hcs (Nat.mul_le_mul_left L (Nat.add_le_add_right hcap (sumList ds)))

/-- When average line degree is at least 4 (`4 * L ≤ sumList ds`), `C4`-freeness implies `12 * L ≤ P * (P - 1)`. -/
theorem four_rich_lines_twelve_le {L P : Nat} (ds : List Nat)
    (hlen : ds.length = L)
    (h4 : 4 * L ≤ sumList ds)
    (hcap : sumPairsTwice ds ≤ P * (P - 1)) :
    12 * L ≤ P * (P - 1) := by
  have hcs := bipartite_c4_free_incidence_bound ds hlen hcap
  cases L with
  | zero => exact Nat.zero_le _
  | succ k =>
      have hL_pos : 0 < k + 1 := Nat.succ_pos k
      let I := sumList ds
      let M := P * (P - 1)
      have hI_ge_L : k + 1 ≤ I := by show k + 1 ≤ sumList ds; omega
      have hI2 : 4 * (k + 1) * (3 * (k + 1)) ≤ I * (I - (k + 1)) := by
        have hsub : 3 * (k + 1) ≤ I - (k + 1) := by omega
        exact Nat.mul_le_mul h4 hsub
      have hI_sub : I * (I - (k + 1)) + I * (k + 1) = I * I := by
        calc I * (I - (k + 1)) + I * (k + 1)
            = I * ((I - (k + 1)) + (k + 1)) := (Nat.mul_add _ _ _).symm
          _ = I * I := by rw [Nat.sub_add_cancel hI_ge_L]
      have hLM : I * (I - (k + 1)) ≤ (k + 1) * M := by
        have hrew : (k + 1) * (M + I) = (k + 1) * M + I * (k + 1) := by
          rw [Nat.mul_add, Nat.mul_comm (k + 1) I]
        have hcs' : I * I ≤ (k + 1) * (M + I) := hcs
        omega
      have h12 : (k + 1) * (12 * (k + 1)) ≤ (k + 1) * M := by
        have h34 : (3 * 4 : Nat) = 12 := rfl
        have hcalc : (k + 1) * (12 * (k + 1)) = 4 * (k + 1) * (3 * (k + 1)) := by
          calc (k + 1) * (12 * (k + 1))
              = (k + 1) * ((3 * 4) * (k + 1)) := by rw [h34]
            _ = 4 * (k + 1) * (3 * (k + 1)) := by ac_rfl
        rw [hcalc]
        exact Nat.le_trans hI2 hLM
      exact le_of_mul_le_mul_left_pure hL_pos h12

/-! ## 5. Ground Certified `ℤ²` Configurations (Structural `List` `decide`) -/

/-- Count how many points in `pts` are collinear with `(p1, p2)`. -/
def countColWith (p1 p2 : Pt) : List Pt → Nat
  | [] => 0
  | p :: ps => (if decide (collinear p1 p2 p) then 1 else 0) + countColWith p1 p2 ps

/-- Check no third point before `p2` or in `pref` lies on `(p1, p2)` (for deduplicating lines). -/
def noEarlierOnLine (p1 p2 : Pt) : List Pt → Bool
  | [] => true
  | p :: ps => !decide (collinear p1 p2 p) && noEarlierOnLine p1 p2 ps

/-- Check all pairs inside `(p1, tail)` together with `full` have at most 4 collinear points. -/
def pairNo5From (p1 : Pt) (full : List Pt) : List Pt → Bool
  | [] => true
  | p2 :: ps => (countColWith p1 p2 full ≤ 4) && pairNo5From p1 full ps

def no5CollinearAll (full : List Pt) : List Pt → Bool
  | [] => true
  | p :: ps => pairNo5From p full ps && no5CollinearAll full ps

def countLinesTail (p1 : Pt) (seenPref full : List Pt) : List Pt → Nat
  | [] => 0
  | p2 :: ps =>
      let add :=
        if noEarlierOnLine p1 p2 seenPref && countColWith p1 p2 full == 4
        then 1 else 0
      add + countLinesTail p1 (p2 :: seenPref) full ps

def countFourLinesAux (seenBefore full : List Pt) : List Pt → Nat
  | [] => 0
  | p1 :: ps =>
      countLinesTail p1 seenBefore full ps + countFourLinesAux (p1 :: seenBefore) full ps

/-- Total exact number of 4-point lines determined by a point list in `ℤ²`. -/
def countFourLines (pts : List Pt) : Nat :=
  countFourLinesAux [] pts pts

/-- Verified exact 4x4 grid (`16` points, `10` four-point lines, strictly no 5 collinear). -/
def config4x4 : List Pt :=
  [(0,0),(0,1),(0,2),(0,3),
   (1,0),(1,1),(1,2),(1,3),
   (2,0),(2,1),(2,2),(2,3),
   (3,0),(3,1),(3,2),(3,3)]

/-- Verified 5x5 minus diagonal (`20` points, `15` four-point lines, strictly no 5 collinear). -/
def config5x5MinusDiag : List Pt :=
  [(0,1),(0,2),(0,3),(0,4),
   (1,0),(1,2),(1,3),(1,4),
   (2,0),(2,1),(2,3),(2,4),
   (3,0),(3,1),(3,2),(3,4),
   (4,0),(4,1),(4,2),(4,3)]

theorem witness_4x4_no5 : no5CollinearAll config4x4 config4x4 = true := by decide
theorem witness_4x4_ten_lines : countFourLines config4x4 = 10 := by decide
theorem witness_5x5md_no5 : no5CollinearAll config5x5MinusDiag config5x5MinusDiag = true := by decide
theorem witness_5x5md_fifteen_lines : countFourLines config5x5MinusDiag = 15 := by decide

/-! ## 6. Axiom Audit (ZERO `Classical.choice`, ZERO `sorryAx`) -/

#print axioms collinear_trans
#print axioms quad_vanish_of_three
#print axioms cubic_vanish_of_four
#print axioms cubic_contains_line_of_four_collinear
#print axioms five_collinear_lattice_coord_const
#print axioms list_cauchy_schwarz
#print axioms bipartite_c4_free_incidence_bound
#print axioms four_rich_lines_twelve_le
#print axioms twelve_mul_lines_le_of_ray_deg
#print axioms witness_5x5md_fifteen_lines

end Erdos101FourCollinear
