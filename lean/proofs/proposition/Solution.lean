import Target
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

private def omegaM : Matrix (Fin 8) (Fin 8) ℂ :=
  fun i j => if i.val + 1 = j.val then 1 else if j.val + 1 = i.val then -1 else 0

private lemma omegaM_apply (i j : Fin 8) :
    omegaM i j = if i.val + 1 = j.val then 1 else if j.val + 1 = i.val then -1 else 0 := rfl

private lemma omegaM_eq_one {i j : Fin 8} (h : i.val + 1 = j.val) : omegaM i j = 1 := by
  rw [omegaM_apply, if_pos h]

private lemma omegaM_eq_neg_one {i j : Fin 8} (h : j.val + 1 = i.val) : omegaM i j = -1 := by
  rw [omegaM_apply, if_neg (by omega), if_pos h]

private lemma omegaM_eq_zero {i j : Fin 8} (h1 : i.val + 1 ≠ j.val) (h2 : j.val + 1 ≠ i.val) :
    omegaM i j = 0 := by
  rw [omegaM_apply, if_neg h1, if_neg h2]

private lemma omegaM_transpose : omegaM.transpose = -omegaM := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, omegaM_apply]
  by_cases h1 : j.val + 1 = i.val
  · have h2 : ¬(i.val + 1 = j.val) := by omega
    simp [h1, h2]
  · by_cases h2 : i.val + 1 = j.val
    · simp [h1, h2]
    · simp [h1, h2]

private def commR {R : Type*} [Ring R] (a b : R) : R := a * b - b * a

private lemma commR_self {R : Type*} [Ring R] (a : R) : commR a a = 0 := sub_self _
private lemma commR_zero_left {R : Type*} [Ring R] (b : R) : commR 0 b = 0 := by simp [commR]
private lemma commR_zero_right {R : Type*} [Ring R] (a : R) : commR a 0 = 0 := by simp [commR]
private lemma commR_antisymm {R : Type*} [Ring R] (a b : R) : commR a b = -commR b a := by
  simp [commR]
private lemma commR_add_left {R : Type*} [Ring R] (a b c : R) :
    commR (a + b) c = commR a c + commR b c := by
  simp only [commR, add_mul, mul_add]; abel
private lemma commR_add_right {R : Type*} [Ring R] (a b c : R) :
    commR a (b + c) = commR a b + commR a c := by
  simp only [commR, add_mul, mul_add]; abel
private lemma commR_neg_left {R : Type*} [Ring R] (a b : R) :
    commR (-a) b = -commR a b := by
  simp only [commR, neg_mul, mul_neg]; abel
private lemma commR_neg_right {R : Type*} [Ring R] (a b : R) :
    commR a (-b) = -commR a b := by
  simp only [commR, neg_mul, mul_neg]; abel
private lemma commR_smul_left {R : Type*} [Ring R] [Algebra ℂ R] (c : ℂ) (a b : R) :
    commR (c • a) b = c • commR a b := by
  simp [commR, smul_sub, smul_mul_assoc, mul_smul_comm]
private lemma commR_smul_right {R : Type*} [Ring R] [Algebra ℂ R] (c : ℂ) (a b : R) :
    commR a (c • b) = c • commR a b := by
  simp [commR, smul_sub, smul_mul_assoc, mul_smul_comm]
private lemma commR_jacobi {R : Type*} [Ring R] (a b c : R) :
    commR (commR a b) c = commR (commR a c) b + commR a (commR b c) := by
  simp only [commR, mul_sub, sub_mul, mul_assoc]; abel

private lemma commR_sum_left {R ι : Type*} [Ring R] (s : Finset ι) (f : ι → R) (b : R) :
    commR (∑ i ∈ s, f i) b = ∑ i ∈ s, commR (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [commR]
  | insert a s ha ih => simp [Finset.sum_insert ha, commR_add_left, ih]

private lemma commR_sum_right {R ι : Type*} [Ring R] (a : R) (s : Finset ι) (f : ι → R) :
    commR a (∑ i ∈ s, f i) = ∑ i ∈ s, commR a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [commR]
  | insert x s hx ih => simp [Finset.sum_insert hx, commR_add_right, ih]

private lemma commR_special {R : Type*} [Ring R] (A B C : R)
    (hAC : A * C = C * A) (hB2 : B * B = 0) (hBCB : B * C * B = -B) :
    commR (commR A B) (commR C B) = -commR A B + commR (B * A * B) C := by
  have h1 : A * (B * (C * B)) = -(A * B) := by
    rw [← mul_assoc B C B, hBCB, mul_neg]
  have h2 : A * (B * (B * C)) = 0 := by
    rw [← mul_assoc B B C, hB2, zero_mul, mul_zero]
  have h3 : B * (A * (C * B)) = B * (C * (A * B)) := by
    rw [← mul_assoc A C B, hAC, mul_assoc]
  have h4 : C * (B * (B * A)) = 0 := by
    rw [← mul_assoc B B A, hB2, zero_mul, mul_zero]
  have h5 : B * (C * (B * A)) = -(B * A) := by
    rw [← mul_assoc B C (B * A), ← mul_assoc (B * C) B A, hBCB, neg_mul]
  simp only [commR, mul_sub, sub_mul, mul_assoc]
  rw [h1, h2, h3, h4, h5]
  abel

private structure TL9Gen (R : Type*) [Ring R] [Algebra ℂ R] where
  e : Fin 8 → R
  sq : ∀ i, e i * e i = 0
  adj : ∀ i j, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → e i * e j * e i = e i
  dist : ∀ i j, (i.val + 1 < j.val ∨ j.val + 1 < i.val) → e i * e j = e j * e i

private noncomputable def xGen {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) (i : Fin 8) : R :=
  (-Complex.I) • g.e i

private lemma xGen_sq {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) (i : Fin 8) :
    xGen g i * xGen g i = 0 := by
  simp [xGen, smul_mul_assoc, mul_smul_comm, g.sq]

private lemma xGen_adj {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) (i j : Fin 8)
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    xGen g i * xGen g j * xGen g i = -xGen g i := by
  simp only [xGen, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [g.adj i j h]
  have hI : (-Complex.I) * ((-Complex.I) * (-Complex.I)) = Complex.I := by
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -Complex.I * this
  rw [hI, neg_smul, neg_neg]

private lemma xGen_dist {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) (i j : Fin 8)
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    xGen g i * xGen g j = xGen g j * xGen g i := by
  simp only [xGen, smul_mul_assoc, mul_smul_comm]
  rw [g.dist i j h]

private noncomputable def xAux {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) (i : ℕ) : ℕ → R
  | 0 => if h : i < 8 then xGen g ⟨i, h⟩ else 0
  | d + 1 => if h : i + d + 1 < 8 then commR (xAux g i d) (xGen g ⟨i + d + 1, h⟩) else 0

private lemma xAux_zero {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) {i : ℕ} (hi : i < 8) :
    xAux g i 0 = xGen g ⟨i, hi⟩ := dif_pos hi

private lemma xAux_succ {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) {i d : ℕ} (h : i + d + 1 < 8) :
    xAux g i (d + 1) = commR (xAux g i d) (xGen g ⟨i + d + 1, h⟩) := dif_pos h

private noncomputable def xMat {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) (i j : Fin 8) : R :=
  if i.val ≤ j.val then xAux g i.val (j.val - i.val) else xAux g j.val (i.val - j.val)

private lemma xMat_symm {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) (i j : Fin 8) :
    xMat g i j = xMat g j i := by
  unfold xMat
  by_cases h : i.val ≤ j.val
  · by_cases h2 : j.val ≤ i.val
    · have hij : i = j := Fin.ext (le_antisymm h h2)
      subst hij; simp
    · simp [h, h2]
  · have h2 : j.val ≤ i.val := le_of_not_ge h
    simp [h, h2]

private lemma xMat_diag {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) (i : Fin 8) :
    xMat g i i = xGen g i := by
  simp [xMat, xAux_zero g i.isLt]

private lemma xMat_of_le {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) (i j : Fin 8)
    (h : i.val ≤ j.val) : xMat g i j = xAux g i.val (j.val - i.val) := by
  simp [xMat, h]

private lemma xAux_comm_xGen_of_gt {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R)
    (i d : ℕ) (k : Fin 8) (h : i + d + 1 < k.val) :
    commR (xAux g i d) (xGen g k) = 0 := by
  induction d with
  | zero =>
    unfold xAux
    split_ifs with hi
    · simp only [commR, sub_eq_zero]
      exact xGen_dist g ⟨i, hi⟩ k (Or.inl (by dsimp; omega))
    · simp [commR]
  | succ d ih =>
    unfold xAux
    split_ifs with hi
    · rw [commR_jacobi, ih (by omega)]
      have hk : commR (xGen g ⟨i + d + 1, hi⟩) (xGen g k) = 0 := by
        simp only [commR, sub_eq_zero]
        exact xGen_dist g ⟨i + d + 1, hi⟩ k (Or.inl (by dsimp; omega))
      rw [hk, commR_zero_left, commR_zero_right, add_zero]
    · simp [commR]

private lemma comm_xGen_triple {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) (a : R) (k : Fin 8) :
    commR (commR a (xGen g k)) (xGen g k) = (-2 : ℂ) • (xGen g k * a * xGen g k) := by
  have hsq : xGen g k * xGen g k = 0 := xGen_sq g k
  have h1 : a * (xGen g k * xGen g k) = 0 := by rw [hsq, mul_zero]
  have h2 : xGen g k * (xGen g k * a) = 0 := by rw [← mul_assoc, hsq, zero_mul]
  simp only [commR, mul_sub, sub_mul, mul_assoc]
  rw [h1, h2]
  rw [show (-2 : ℂ) • (xGen g k * (a * xGen g k)) =
      -(xGen g k * (a * xGen g k) + xGen g k * (a * xGen g k)) by
    rw [neg_smul, two_smul]]
  abel

private lemma xGen_mul_xAux_mul_xGen {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R)
    (i d : ℕ) (k : Fin 8) (hk : k.val = i + d + 1) :
    xGen g k * xAux g i d * xGen g k = if d = 0 then -xGen g k else 0 := by
  cases d with
  | zero =>
    have hi0 : i < 8 := by omega
    rw [xAux_zero g hi0, if_pos rfl]
    exact xGen_adj g k ⟨i, hi0⟩ (Or.inr (by dsimp; omega))
  | succ d' =>
    rw [if_neg (Nat.succ_ne_zero d')]
    have hi1 : i + d' + 1 < 8 := by omega
    rw [xAux_succ g hi1]
    have hcomm : xGen g k * xAux g i d' = xAux g i d' * xGen g k := by
      have hc := xAux_comm_xGen_of_gt g i d' k (by omega)
      simp only [commR, sub_eq_zero] at hc
      exact hc.symm
    have hadj : xGen g k * xGen g ⟨i + d' + 1, hi1⟩ * xGen g k = -xGen g k :=
      xGen_adj g k ⟨i + d' + 1, hi1⟩ (Or.inr (by dsimp; omega))
    have h1 : xGen g k * (xAux g i d' * xGen g ⟨i + d' + 1, hi1⟩) * xGen g k =
        xAux g i d' * (-xGen g k) := by
      calc xGen g k * (xAux g i d' * xGen g ⟨i + d' + 1, hi1⟩) * xGen g k
          = (xGen g k * xAux g i d') * xGen g ⟨i + d' + 1, hi1⟩ * xGen g k := by simp only [mul_assoc]
        _ = xAux g i d' * (xGen g k * xGen g ⟨i + d' + 1, hi1⟩ * xGen g k) := by
            rw [hcomm]; simp only [mul_assoc]
        _ = xAux g i d' * (-xGen g k) := by rw [hadj]
    have h2 : xGen g k * (xGen g ⟨i + d' + 1, hi1⟩ * xAux g i d') * xGen g k =
        (-xGen g k) * xAux g i d' := by
      calc xGen g k * (xGen g ⟨i + d' + 1, hi1⟩ * xAux g i d') * xGen g k
          = xGen g k * xGen g ⟨i + d' + 1, hi1⟩ * (xAux g i d' * xGen g k) := by simp only [mul_assoc]
        _ = (xGen g k * xGen g ⟨i + d' + 1, hi1⟩ * xGen g k) * xAux g i d' := by
            rw [← hcomm]; simp only [mul_assoc]
        _ = (-xGen g k) * xAux g i d' := by rw [hadj]
    simp only [commR, mul_sub, sub_mul]
    rw [h1, h2, mul_neg, neg_mul, hcomm, sub_self]

private lemma xAux_comm_xGen_eq_right {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R)
    (i d : ℕ) (k : Fin 8) (hk : k.val = i + d + 1) :
    commR (xAux g i (d + 1)) (xGen g k) = if d = 0 then (2 : ℂ) • xGen g k else 0 := by
  have hi : i + d + 1 < 8 := by omega
  have hkeq : (⟨i + d + 1, hi⟩ : Fin 8) = k := Fin.ext hk.symm
  rw [xAux_succ g hi, hkeq, comm_xGen_triple, xGen_mul_xAux_mul_xGen g i d k hk]
  split_ifs <;> simp

private lemma xAux_comm_xGen_all {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) (d : ℕ) :
    ∀ (i : ℕ) (hi : i + d < 8) (k : Fin 8),
      commR (xAux g i d) (xGen g k) =
        if d = 0 then
          omegaM ⟨i, by omega⟩ k • xMat g ⟨i, by omega⟩ k
        else
          (if k.val = i then (2 : ℂ) else 1) • (omegaM ⟨i + d, hi⟩ k • xMat g ⟨i, by omega⟩ k) +
          (if k.val = i + d then (2 : ℂ) else 1) • (omegaM ⟨i, by omega⟩ k • xMat g ⟨i + d, hi⟩ k) := by
  induction d with
  | zero =>
    intro i hi k
    have hi0 : i < 8 := by omega
    rw [if_pos rfl, xAux_zero g hi0]
    by_cases h1 : i + 1 = k.val
    · rw [omegaM_eq_one (by dsimp; omega), one_smul, xMat_of_le g ⟨i, hi0⟩ k (by dsimp; omega)]
      rw [show k.val - (⟨i, hi0⟩ : Fin 8).val = 1 by dsimp; omega, xAux_succ g (by dsimp; omega), xAux_zero g (by dsimp; omega)]
      congr 2; exact Fin.ext (by dsimp; omega)
    · by_cases h2 : k.val + 1 = i
      · rw [omegaM_eq_neg_one (by dsimp; omega), neg_smul, one_smul]
        rw [xMat_symm, xMat_of_le g k ⟨i, hi0⟩ (by dsimp; omega)]
        rw [show (⟨i, hi0⟩ : Fin 8).val - k.val = 1 by dsimp; omega]
        rw [xAux_succ g (by omega), xAux_zero g k.isLt, commR_antisymm]
        congr 3; exact Fin.ext (by dsimp; omega)
      · by_cases h3 : i = k.val
        · have hkeq : (⟨i, hi0⟩ : Fin 8) = k := Fin.ext h3
          rw [omegaM_eq_zero (by dsimp; omega) (by dsimp; omega), zero_smul, hkeq, commR_self]
        · rw [omegaM_eq_zero (by dsimp; omega) (by dsimp; omega), zero_smul]
          simp only [commR, sub_eq_zero]
          exact xGen_dist g ⟨i, hi0⟩ k (by dsimp; omega)
  | succ d ih =>
    intro i hi k
    rw [if_neg (Nat.succ_ne_zero d)]
    have hj : i + d + 1 < 8 := by omega
    have hstep : xAux g i (d + 1) = commR (xAux g i d) (xGen g ⟨i + d + 1, hj⟩) := xAux_succ g hj
    by_cases hkj : k.val = i + d + 1
    · rw [xAux_comm_xGen_eq_right g i d k hkj]
      rw [omegaM_eq_zero (i := ⟨i + (d + 1), hi⟩) (j := k) (by dsimp; omega) (by dsimp; omega)]
      rw [zero_smul, smul_zero, zero_add, if_pos (by omega : k.val = i + (d + 1))]
      by_cases hd0 : d = 0
      · subst hd0
        rw [omegaM_eq_one (i := ⟨i, by omega⟩) (j := k) (by dsimp; omega)]
        have hkeq : (⟨i + 1, hi⟩ : Fin 8) = k := Fin.ext hkj.symm
        simp [hkeq, xMat_diag]
      · rw [omegaM_eq_zero (i := ⟨i, by omega⟩) (j := k) (by dsimp; omega) (by dsimp; omega)]
        simp [hd0]
    · by_cases hkj_gt : k.val = i + d + 2
      · rw [omegaM_eq_one (i := ⟨i + (d + 1), hi⟩) (j := k) (by dsimp; omega)]
        rw [omegaM_eq_zero (i := ⟨i, by omega⟩) (j := k) (by dsimp; omega) (by dsimp; omega)]
        rw [zero_smul, smul_zero, add_zero, one_smul, if_neg (by omega : ¬(k.val = i)), one_smul]
        rw [xMat_of_le g ⟨i, by omega⟩ k (by dsimp; omega)]
        rw [show k.val - (⟨i, by omega⟩ : Fin 8).val = d + 2 by dsimp; omega]
        dsimp only
        rw [xAux_succ g (i := i) (d := d + 1) (by omega)]
        congr 2; exact Fin.ext (by dsimp; omega)
      · by_cases hkj_lt : k.val = i + d
        · rw [hstep, commR_jacobi]
          by_cases hd0 : d = 0
          · subst hd0
            have hki : (⟨i, by omega⟩ : Fin 8) = k := Fin.ext (by dsimp; omega)
            rw [xAux_zero g (by omega), hki, commR_self, commR_zero_left, zero_add]
            rw [commR_antisymm (xGen g k) (commR (xGen g ⟨i + 0 + 1, hj⟩) (xGen g k))]
            rw [comm_xGen_triple, xGen_adj g k ⟨i + 0 + 1, hj⟩ (Or.inl (by dsimp; omega))]
            rw [omegaM_eq_neg_one (i := ⟨i + 1, hi⟩) (j := k) (by dsimp; omega)]
            rw [omegaM_eq_zero (i := k) (j := k) (by omega) (by omega)]
            rw [zero_smul, smul_zero, add_zero, if_pos (by omega : k.val = i), xMat_diag]
            simp [smul_smul]
          · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
            have h1 : commR (xAux g i (d' + 1)) (xGen g k) = if d' = 0 then (2 : ℂ) • xGen g k else 0 :=
              xAux_comm_xGen_eq_right g i d' k (by omega)
            rw [h1]
            have hstep' : xAux g i (d' + 1) = commR (xAux g i d') (xGen g k) := by
              rw [xAux_succ g (by omega)]; congr 2; exact Fin.ext (by dsimp; omega)
            have hAC : xAux g i d' * xGen g ⟨i + (d' + 1) + 1, hj⟩ =
                xGen g ⟨i + (d' + 1) + 1, hj⟩ * xAux g i d' := by
              have hc := xAux_comm_xGen_of_gt g i d' ⟨i + (d' + 1) + 1, hj⟩ (by dsimp; omega)
              simp only [commR, sub_eq_zero] at hc; exact hc
            have hBCB : xGen g k * xGen g ⟨i + (d' + 1) + 1, hj⟩ * xGen g k = -xGen g k :=
              xGen_adj g k ⟨i + (d' + 1) + 1, hj⟩ (Or.inl (by dsimp; omega))
            rw [hstep', commR_special (xAux g i d') (xGen g k) (xGen g ⟨i + (d' + 1) + 1, hj⟩) hAC (xGen_sq g k) hBCB]
            rw [xGen_mul_xAux_mul_xGen g i d' k (by omega)]
            rw [omegaM_eq_neg_one (i := ⟨i + (d' + 1 + 1), hi⟩) (j := k) (by dsimp; omega)]
            rw [if_neg (by omega : ¬(k.val = i)), one_smul, neg_smul, one_smul]
            have hmat1 : xMat g ⟨i, by omega⟩ k = commR (xAux g i d') (xGen g k) := by
              rw [xMat_of_le g ⟨i, by omega⟩ k (by dsimp; omega)]
              rw [show k.val - (⟨i, by omega⟩ : Fin 8).val = d' + 1 by dsimp; omega, hstep']
            rw [hmat1]
            cases d' with
            | zero =>
              rw [omegaM_eq_one (i := ⟨i, by omega⟩) (j := k) (by dsimp; omega)]
              rw [if_neg (by omega : ¬(k.val = i + (0 + 1 + 1))), one_smul, one_smul]
              have hmat2 : xMat g ⟨i + (0 + 1 + 1), hi⟩ k = commR (xGen g k) (xGen g ⟨i + (0 + 1) + 1, hj⟩) := by
                rw [xMat_symm, xMat_of_le g k ⟨i + 2, hi⟩ (by dsimp; omega)]
                rw [show (⟨i + 2, hi⟩ : Fin 8).val - k.val = 1 by dsimp; omega]
                rw [xAux_succ g (by omega), xAux_zero g k.isLt]
                congr 2; exact Fin.ext (by dsimp; omega)
              rw [hmat2, if_pos rfl, if_pos rfl, commR_smul_left, commR_neg_left, two_smul]
              abel
            | succ d'' =>
              rw [omegaM_eq_zero (i := ⟨i, by omega⟩) (j := k) (by dsimp; omega) (by dsimp; omega)]
              rw [zero_smul, smul_zero, add_zero]
              simp [commR_zero_left]
        · have hdist : commR (xGen g ⟨i + d + 1, hj⟩) (xGen g k) = 0 := by
            simp only [commR, sub_eq_zero]
            exact xGen_dist g ⟨i + d + 1, hj⟩ k (by dsimp; omega)
          rw [hstep, commR_jacobi, hdist, commR_zero_right, add_zero, ih i (by omega) k]
          rw [omegaM_eq_zero (i := ⟨i + (d + 1), hi⟩) (j := k) (by dsimp; omega) (by dsimp; omega)]
          rw [zero_smul, smul_zero, zero_add, if_neg (by omega : ¬(k.val = i + (d + 1))), one_smul]
          by_cases hd0 : d = 0
          · subst hd0
            rw [if_pos rfl, commR_smul_left]
            by_cases hki_lt : k.val + 1 = i
            · rw [omegaM_eq_neg_one (i := ⟨i, by omega⟩) (j := k) (by dsimp; omega)]
              rw [neg_smul, one_smul, neg_smul, one_smul]
              have h1 : xMat g ⟨i, by omega⟩ k = xAux g k.val 1 := by
                rw [xMat_symm, xMat_of_le g k ⟨i, by omega⟩ (by dsimp; omega)]
                rw [show (⟨i, by omega⟩ : Fin 8).val - k.val = 1 by dsimp; omega]
              have h2 : xMat g ⟨i + 1, hi⟩ k = xAux g k.val 2 := by
                rw [xMat_symm, xMat_of_le g k ⟨i + 1, hi⟩ (by dsimp; omega)]
                rw [show (⟨i + 1, hi⟩ : Fin 8).val - k.val = 2 by dsimp; omega]
              rw [h1, h2, xAux_succ g (i := k.val) (d := 1) (by omega)]
              congr 3; exact Fin.ext (by dsimp; omega)
            · rw [omegaM_eq_zero (i := ⟨i, by omega⟩) (j := k) (by dsimp; omega) (by dsimp; omega)]
              simp [commR_zero_left]
          · rw [if_neg hd0, commR_add_left, commR_smul_left, commR_smul_left, commR_smul_left, commR_smul_left]
            have hkill : omegaM ⟨i + d, by omega⟩ k • commR (xMat g ⟨i, by omega⟩ k) (xGen g ⟨i + d + 1, hj⟩) = 0 := by
              by_cases hlt : k.val < i + d
              · have hc : commR (xMat g ⟨i, by omega⟩ k) (xGen g ⟨i + d + 1, hj⟩) = 0 := by
                  by_cases hle : i ≤ k.val
                  · rw [xMat_of_le g ⟨i, by omega⟩ k (by dsimp; omega)]
                    exact xAux_comm_xGen_of_gt g i (k.val - i) ⟨i + d + 1, hj⟩ (by dsimp; omega)
                  · rw [xMat_symm, xMat_of_le g k ⟨i, by omega⟩ (by dsimp; omega)]
                    exact xAux_comm_xGen_of_gt g k.val (i - k.val) ⟨i + d + 1, hj⟩ (by dsimp; omega)
                rw [hc, smul_zero]
              · rw [omegaM_eq_zero (i := ⟨i + d, by omega⟩) (j := k) (by dsimp; omega) (by dsimp; omega), zero_smul]
            rw [hkill, smul_zero, zero_add, if_neg (by omega : ¬(k.val = i + d)), one_smul]
            by_cases hki : k.val + 1 = i ∨ i + 1 = k.val
            · rcases hki with hki_lt | hki_gt
              · have h1 : xMat g ⟨i + d, by omega⟩ k = xAux g k.val (d + 1) := by
                  rw [xMat_symm, xMat_of_le g k ⟨i + d, by omega⟩ (by dsimp; omega)]
                  rw [show (⟨i + d, by omega⟩ : Fin 8).val - k.val = d + 1 by dsimp; omega]
                have h2 : xMat g ⟨i + (d + 1), hi⟩ k = xAux g k.val (d + 2) := by
                  rw [xMat_symm, xMat_of_le g k ⟨i + (d + 1), hi⟩ (by dsimp; omega)]
                  rw [show (⟨i + (d + 1), hi⟩ : Fin 8).val - k.val = d + 2 by dsimp; omega]
                rw [h1, h2, xAux_succ g (i := k.val) (d := d + 1) (by omega)]
                congr 2; congr 1; exact Fin.ext (by dsimp; omega)
              · have h1 : xMat g ⟨i + d, by omega⟩ k = xAux g k.val (d - 1) := by
                  rw [xMat_symm, xMat_of_le g k ⟨i + d, by omega⟩ (by dsimp; omega)]
                  rw [show (⟨i + d, by omega⟩ : Fin 8).val - k.val = d - 1 by dsimp; omega]
                have h2 : xMat g ⟨i + (d + 1), hi⟩ k = xAux g k.val d := by
                  rw [xMat_symm, xMat_of_le g k ⟨i + (d + 1), hi⟩ (by dsimp; omega)]
                  rw [show (⟨i + (d + 1), hi⟩ : Fin 8).val - k.val = d by dsimp; omega]
                rw [h1, h2]
                obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
                rw [Nat.succ_sub_one]
                rw [xAux_succ g (i := k.val) (d := d') (by omega)]
                congr 2
                congr 1; exact Fin.ext (by dsimp; omega)
            · rw [omegaM_eq_zero (i := ⟨i, by omega⟩) (j := k) (by dsimp; omega) (by dsimp; omega)]
              simp

private noncomputable def phi {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R)
    (A : Matrix (Fin 8) (Fin 8) ℂ) : R :=
  ∑ i : Fin 8, ∑ j : Fin 8, (if i = j then A i i else (1 / 2 : ℂ) * A i j) • xMat g i j

private lemma phi_add {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R)
    (A B : Matrix (Fin 8) (Fin 8) ℂ) : phi g (A + B) = phi g A + phi g B := by
  simp only [phi, Matrix.add_apply, ← Finset.sum_add_distrib]
  congr 1; ext i; congr 1; ext j
  split_ifs <;> simp [add_smul, mul_add]

private lemma phi_sub {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R)
    (A B : Matrix (Fin 8) (Fin 8) ℂ) : phi g (A - B) = phi g A - phi g B := by
  simp only [phi, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  congr 1; ext i; congr 1; ext j
  split_ifs <;> simp [sub_smul, mul_sub]

private lemma phi_smul {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R)
    (c : ℂ) (A : Matrix (Fin 8) (Fin 8) ℂ) : phi g (c • A) = c • phi g A := by
  simp only [phi, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum]
  congr 1; ext i; congr 1; ext j
  split_ifs
  · rw [smul_smul]
  · rw [smul_smul]; congr 1; ring

private lemma phi_zero {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) : phi g 0 = 0 := by
  simp [phi]

private lemma phi_sum {R ι : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R)
    (s : Finset ι) (f : ι → Matrix (Fin 8) (Fin 8) ℂ) :
    phi g (∑ i ∈ s, f i) = ∑ i ∈ s, phi g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phi_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, phi_add, ih]

private def eUnit (i j : Fin 8) : Matrix (Fin 8) (Fin 8) ℂ :=
  fun a b => if a = i ∧ b = j then 1 else 0

private lemma eUnit_apply (i j a b : Fin 8) :
    eUnit i j a b = if a = i ∧ b = j then 1 else 0 := rfl

private def sBasis (i j : Fin 8) : Matrix (Fin 8) (Fin 8) ℂ :=
  if i = j then eUnit i i else eUnit i j + eUnit j i

private lemma sBasis_symm (i j : Fin 8) : sBasis i j = sBasis j i := by
  unfold sBasis
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', add_comm]

private lemma sBasis_transpose (i j : Fin 8) : (sBasis i j).transpose = sBasis i j := by
  ext a b
  unfold sBasis
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, Matrix.transpose_apply, eUnit_apply]
    by_cases h1 : b = i ∧ a = i <;> by_cases h2 : a = i ∧ b = i <;> simp [h1, h2] <;> tauto
  · simp only [h, ↓reduceIte, Matrix.transpose_apply, Matrix.add_apply, eUnit_apply]
    have h1 : (if b = i ∧ a = j then (1 : ℂ) else 0) = if a = j ∧ b = i then 1 else 0 := by
      simp [and_comm]
    have h2 : (if b = j ∧ a = i then (1 : ℂ) else 0) = if a = i ∧ b = j then 1 else 0 := by
      simp [and_comm]
    rw [h1, h2, add_comm]

private lemma phi_eUnit {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) (i j : Fin 8) :
    phi g (eUnit i j) = (if i = j then (1 : ℂ) else 1 / 2) • xMat g i j := by
  unfold phi
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · by_cases h : i = j <;> simp [h, eUnit_apply]
    · intro b _ hbj
      by_cases h : i = b
      · subst h; simp [eUnit_apply, hbj]
      · simp [h, eUnit_apply, hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    apply Finset.sum_eq_zero
    intro b _
    by_cases h : a = b
    · subst h; simp [eUnit_apply, hai]
    · simp [h, eUnit_apply, hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma phi_sBasis {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) (i j : Fin 8) :
    phi g (sBasis i j) = xMat g i j := by
  unfold sBasis
  by_cases h : i = j
  · subst h; simp [phi_eUnit]
  · rw [if_neg h, phi_add, phi_eUnit, phi_eUnit, if_neg h, if_neg (Ne.symm h), xMat_symm g j i]
    rw [← add_smul]
    norm_num

private lemma phi_one {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) :
    phi g 1 = ∑ i : Fin 8, xGen g i := by
  unfold phi
  congr 1; ext i
  rw [Finset.sum_eq_single i]
  · simp [xMat_diag]
  · intro j _ hji
    simp [Matrix.one_apply, Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sym_decomp (A : Matrix (Fin 8) (Fin 8) ℂ) (hA : A.transpose = A) :
    A = ∑ i : Fin 8, ∑ j : Fin 8, (if i = j then A i i else (1 / 2 : ℂ) * A i j) • sBasis i j := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp [sBasis, eUnit_apply]
      · intro j _ hja
        simp [sBasis, eUnit_apply, Ne.symm hja, hja]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro i _ hia
      apply Finset.sum_eq_zero
      intro j _
      by_cases hij : i = j
      · subst hij; simp [sBasis, eUnit_apply, hia.symm]
      · simp [sBasis, hij, eUnit_apply, hia.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · have hsym : A b a = A a b := by
      have h := congr_fun (congr_fun hA a) b
      simpa [Matrix.transpose_apply] using h
    have hsum : ∀ i j : Fin 8,
        (if i = j then A i i else (1 / 2 : ℂ) * A i j) * sBasis i j a b =
          if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (1 / 2 : ℂ) * A a b else 0 := by
      intro i j
      by_cases h1 : i = a ∧ j = b
      · rcases h1 with ⟨rfl, rfl⟩
        simp [sBasis, hab, eUnit_apply]
      · by_cases h2 : i = b ∧ j = a
        · rcases h2 with ⟨rfl, rfl⟩
          simp [sBasis, hab, Ne.symm hab, eUnit_apply, hsym]
        · have hnot : ¬((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
            rintro (hp | hp)
            · exact h1 hp
            · exact h2 hp
          rw [if_neg hnot]
          by_cases hij : i = j
          · subst hij
            have hne : ¬(a = i ∧ b = i) := fun ⟨h3, h4⟩ => hab (h3.trans h4.symm)
            simp only [↓reduceIte, sBasis, eUnit_apply, if_neg hne, mul_zero]
          · have h3 : ¬(a = i ∧ b = j) := fun ⟨h5, h6⟩ => h1 ⟨h5.symm, h6.symm⟩
            have h4 : ¬(a = j ∧ b = i) := fun ⟨h5, h6⟩ => h2 ⟨h6.symm, h5.symm⟩
            simp only [hij, ↓reduceIte, sBasis, Matrix.add_apply, eUnit_apply, if_neg h3, if_neg h4, add_zero, mul_zero]
    simp_rw [hsum]
    have hrow : ∀ i : Fin 8,
        (∑ j : Fin 8, if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (1 / 2 : ℂ) * A a b else 0) =
          if i = a then (1 / 2 : ℂ) * A a b else if i = b then (1 / 2 : ℂ) * A a b else 0 := by
      intro i
      by_cases hia : i = a
      · subst hia
        rw [if_pos rfl, Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [hjb, hab]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · rw [if_neg hia]
        by_cases hib : i = b
        · subst hib
          rw [if_pos rfl, Finset.sum_eq_single a]
          · simp
          · intro j _ hja; simp [hja, hia]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · rw [if_neg hib]
          apply Finset.sum_eq_zero; intro j _; simp [hia, hib]
    simp_rw [hrow]
    have hsplit : (∑ i : Fin 8, if i = a then (1 / 2 : ℂ) * A a b else if i = b then (1 / 2 : ℂ) * A a b else 0) =
        (1 / 2 : ℂ) * A a b + (1 / 2 : ℂ) * A a b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [↓reduceIte]
      congr 1
      rw [Finset.sum_eq_single b]
      · simp [Ne.symm hab]
      · intro i hi hib
        have hia : i ≠ a := (Finset.mem_erase.mp hi).1
        simp [hia, hib]
      · intro hb
        exfalso; exact hb (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)
    rw [hsplit]
    ring

private def brM (A B : Matrix (Fin 8) (Fin 8) ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  A * omegaM * B - B * omegaM * A

private lemma brM_symm {A B : Matrix (Fin 8) (Fin 8) ℂ} (hA : A.transpose = A) (hB : B.transpose = B) :
    (brM A B).transpose = brM A B := by
  unfold brM
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, hA, hB, omegaM_transpose]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_sub_neg, Matrix.mul_assoc]

private lemma brM_jacobi (A B C : Matrix (Fin 8) (Fin 8) ℂ) :
    brM (brM A B) C = brM (brM A C) B + brM A (brM B C) := by
  simp only [brM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

private lemma brM_sBasis_eUnit_diag (i j k : Fin 8) :
    brM (sBasis i j) (eUnit k k) =
      if i = j then
        omegaM i k • sBasis i k
      else
        (if k = i then (2 : ℂ) else 1) • (omegaM j k • sBasis i k) +
        (if k = j then (2 : ℂ) else 1) • (omegaM i k • sBasis j k) := by
  ext a b
  have hmul : ∀ p q : Fin 8,
      (eUnit p q * omegaM * eUnit k k) a b = if a = p ∧ b = k then omegaM q k else 0 := by
    intro p q
    simp only [Matrix.mul_apply, eUnit_apply]
    rw [Finset.sum_eq_single k]
    · by_cases hbk : b = k
      · subst hbk
        simp only [and_self, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single q]
        · by_cases hap : a = p <;> simp [hap]
        · intro r _ hrq; simp [hrq]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      · simp [hbk]
    · intro r _ hrk; simp [hrk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hmul2 : ∀ p q : Fin 8,
      (eUnit k k * omegaM * eUnit p q) a b = if a = k ∧ b = q then omegaM k p else 0 := by
    intro p q
    simp only [Matrix.mul_apply, eUnit_apply]
    rw [Finset.sum_eq_single p]
    · by_cases hbq : b = q
      · subst hbq
        simp only [and_self, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single k]
        · by_cases hak : a = k <;> simp [hak]
        · intro r _ hrk; simp [hrk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · simp [hbq]
    · intro r _ hrp; simp [hrp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have hom_anti : ∀ x y : Fin 8, omegaM y x = -omegaM x y := by
    intro x y
    have h := congr_fun (congr_fun omegaM_transpose x) y
    simpa [Matrix.transpose_apply] using h
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, brM, sBasis, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul, hmul2]
    by_cases hik : i = k
    · subst hik
      have h0 : omegaM i i = 0 := omegaM_eq_zero (by omega) (by omega)
      simp [h0]
    · simp only [hik, ↓reduceIte, Matrix.add_apply, eUnit_apply]
      rw [hom_anti i k]
      by_cases h1 : a = i ∧ b = k <;> by_cases h2 : a = k ∧ b = i
      · exfalso; exact hik (h1.1.symm.trans h2.1)
      · simp [h1, hik]
      · simp [h2, hik]
      · simp [h1, h2]
  · simp only [h, ↓reduceIte, brM, sBasis, Matrix.add_mul, Matrix.mul_add, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, hmul, hmul2]
    rw [hom_anti j k, hom_anti i k]
    by_cases hki : k = i <;> by_cases hkj : k = j
    · exact absurd (hki.symm.trans hkj) h
    · subst hki
      simp only [↓reduceIte, h, hkj, eUnit_apply]
      have h0 : omegaM k k = 0 := omegaM_eq_zero (by omega) (by omega)
      simp only [h0, neg_zero, zero_mul, mul_zero, add_zero, ite_self]
      by_cases h1 : a = k ∧ b = k <;> simp [h1] <;> ring
    · subst hkj
      simp only [↓reduceIte, h, hki, eUnit_apply]
      have h0 : omegaM k k = 0 := omegaM_eq_zero (by omega) (by omega)
      simp only [h0, neg_zero, zero_mul, mul_zero, zero_add, ite_self]
      by_cases h1 : a = k ∧ b = k <;> simp [h1] <;> ring
    · simp only [hki, hkj, Ne.symm hki, Ne.symm hkj, ↓reduceIte, one_mul, Matrix.add_apply, eUnit_apply]
      by_cases c1 : a = i ∧ b = k
      · rcases c1 with ⟨rfl, rfl⟩
        simp [h, hki, Ne.symm hki]
      · by_cases c2 : a = j ∧ b = k
        · rcases c2 with ⟨rfl, rfl⟩
          simp [h, Ne.symm h, hkj, Ne.symm hkj]
        · by_cases c3 : a = k ∧ b = j
          · rcases c3 with ⟨rfl, rfl⟩
            simp [h, Ne.symm h, hkj, Ne.symm hkj]
          · by_cases c4 : a = k ∧ b = i
            · rcases c4 with ⟨rfl, rfl⟩
              simp [h, Ne.symm h, hki, Ne.symm hki]
            · simp [c1, c2, c3, c4]

private lemma phi_brM_xGen {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R)
    (i j k : Fin 8) :
    commR (xMat g i j) (xGen g k) = phi g (brM (sBasis i j) (eUnit k k)) := by
  wlog hij : i.val ≤ j.val generalizing i j
  · rw [xMat_symm, sBasis_symm]
    exact this j i (le_of_not_ge hij)
  rw [brM_sBasis_eUnit_diag i j k, xMat_of_le g i j hij]
  have hcomm := xAux_comm_xGen_all g (j.val - i.val) i.val (by omega) k
  rw [hcomm]
  by_cases h : i = j
  · subst h
    simp only [Nat.sub_self, ↓reduceIte, phi_smul, phi_sBasis]
  · have hne : j.val - i.val ≠ 0 := fun hz => h (Fin.ext (by omega))
    rw [if_neg hne, if_neg h, phi_add, phi_smul, phi_smul, phi_smul, phi_smul, phi_sBasis, phi_sBasis]
    have h1 : (⟨i.val, by omega⟩ : Fin 8) = i := Fin.ext rfl
    have h2 : (⟨i.val + (j.val - i.val), by omega⟩ : Fin 8) = j := Fin.ext (by dsimp; omega)
    have h3 : (k.val = i.val) ↔ (k = i) := ⟨fun hk => Fin.ext hk, fun hk => by rw [hk]⟩
    have h4 : (k.val = i.val + (j.val - i.val)) ↔ (k = j) :=
      ⟨fun hk => Fin.ext (by omega), fun hk => by rw [hk]; omega⟩
    simp only [h1, h2, h3, h4]

private lemma phi_brM_right_xGen {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R)
    (A : Matrix (Fin 8) (Fin 8) ℂ) (hA : A.transpose = A) (k : Fin 8) :
    commR (phi g A) (xGen g k) = phi g (brM A (eUnit k k)) := by
  conv_rhs => rw [sym_decomp A hA]
  simp only [brM, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← Finset.sum_sub_distrib, ← smul_sub, phi_sum, phi_smul]
  simp only [phi, commR_sum_left, commR_smul_left]
  congr 1; ext i; congr 1; ext j; congr 1
  exact phi_brM_xGen g i j k

private lemma phi_brM {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R)
    (A B : Matrix (Fin 8) (Fin 8) ℂ) (hA : A.transpose = A) (hB : B.transpose = B) :
    commR (phi g A) (phi g B) = phi g (brM A B) := by
  suffices hbasis : ∀ (d : ℕ) (a : ℕ) (ha : a + d < 8) (X : Matrix (Fin 8) (Fin 8) ℂ),
      X.transpose = X →
      commR (phi g X) (xAux g a d) = phi g (brM X (sBasis ⟨a, by omega⟩ ⟨a + d, ha⟩)) by
    conv_rhs => rw [sym_decomp B hB]
    simp only [brM, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Finset.sum_sub_distrib, ← smul_sub, phi_sum, phi_smul]
    conv_lhs => unfold phi
    simp only [commR_sum_right, commR_smul_right]
    congr 1; ext i; congr 1; ext j; congr 1
    by_cases hij : i.val ≤ j.val
    · rw [xMat_of_le g i j hij]
      have h := hbasis (j.val - i.val) i.val (by omega) A hA
      have h1 : (⟨i.val, by omega⟩ : Fin 8) = i := Fin.ext rfl
      have h2 : (⟨i.val + (j.val - i.val), by omega⟩ : Fin 8) = j := Fin.ext (by dsimp; omega)
      rw [h1, h2] at h
      exact h
    · rw [xMat_symm, xMat_of_le g j i (le_of_not_ge hij), sBasis_symm]
      have h := hbasis (i.val - j.val) j.val (by omega) A hA
      have h1 : (⟨j.val, by omega⟩ : Fin 8) = j := Fin.ext rfl
      have h2 : (⟨j.val + (i.val - j.val), by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
      rw [h1, h2] at h
      exact h
  intro d
  induction d with
  | zero =>
    intro a ha X hX
    have ha0 : a < 8 := by omega
    rw [xAux_zero g ha0]
    have hs : sBasis ⟨a, ha0⟩ ⟨a + 0, ha⟩ = eUnit ⟨a, ha0⟩ ⟨a, ha0⟩ := by
      have heq : (⟨a, ha0⟩ : Fin 8) = ⟨a + 0, ha⟩ := Fin.ext rfl
      rw [← heq]; simp [sBasis]
    rw [hs]
    exact phi_brM_right_xGen g X hX ⟨a, ha0⟩
  | succ d ih =>
    intro a ha X hX
    have hstep_tl : xAux g a (d + 1) = commR (xAux g a d) (xGen g ⟨a + d + 1, ha⟩) := xAux_succ g ha
    have hstep_m : sBasis ⟨a, by omega⟩ ⟨a + (d + 1), ha⟩ =
        brM (sBasis ⟨a, by omega⟩ ⟨a + d, by omega⟩) (eUnit ⟨a + d + 1, ha⟩ ⟨a + d + 1, ha⟩) := by
      rw [brM_sBasis_eUnit_diag ⟨a, by omega⟩ ⟨a + d, by omega⟩ ⟨a + d + 1, ha⟩]
      by_cases hd0 : d = 0
      · subst hd0
        have heq : (⟨a, by omega⟩ : Fin 8) = ⟨a + 0, by omega⟩ := Fin.ext rfl
        rw [if_pos heq]
        have hom1 : omegaM ⟨a, by omega⟩ ⟨a + 0 + 1, ha⟩ = 1 := omegaM_eq_one rfl
        rw [hom1, one_smul]
      · have hne : (⟨a, by omega⟩ : Fin 8) ≠ ⟨a + d, by omega⟩ := by
          intro he; have := congr_arg Fin.val he; dsimp at this; omega
        rw [if_neg hne]
        have hom1 : omegaM ⟨a + d, by omega⟩ ⟨a + d + 1, ha⟩ = 1 := omegaM_eq_one rfl
        have hom2 : omegaM ⟨a, by omega⟩ ⟨a + d + 1, ha⟩ = 0 := omegaM_eq_zero (by dsimp; omega) (by dsimp; omega)
        have hne2 : (⟨a + d + 1, ha⟩ : Fin 8) ≠ ⟨a, by omega⟩ := by
          intro he; have := congr_arg Fin.val he; dsimp at this; omega
        rw [hom1, hom2, zero_smul, smul_zero, add_zero, one_smul, if_neg hne2, one_smul]
        rfl
    rw [hstep_tl, hstep_m]
    have hjac_tl : commR (phi g X) (commR (xAux g a d) (xGen g ⟨a + d + 1, ha⟩)) =
        commR (commR (phi g X) (xAux g a d)) (xGen g ⟨a + d + 1, ha⟩) -
        commR (commR (phi g X) (xGen g ⟨a + d + 1, ha⟩)) (xAux g a d) := by
      have := commR_jacobi (phi g X) (xAux g a d) (xGen g ⟨a + d + 1, ha⟩)
      exact eq_sub_of_add_eq' this.symm
    have hjac_m : brM X (brM (sBasis ⟨a, by omega⟩ ⟨a + d, by omega⟩) (eUnit ⟨a + d + 1, ha⟩ ⟨a + d + 1, ha⟩)) =
        brM (brM X (sBasis ⟨a, by omega⟩ ⟨a + d, by omega⟩)) (eUnit ⟨a + d + 1, ha⟩ ⟨a + d + 1, ha⟩) -
        brM (brM X (eUnit ⟨a + d + 1, ha⟩ ⟨a + d + 1, ha⟩)) (sBasis ⟨a, by omega⟩ ⟨a + d, by omega⟩) := by
      have := brM_jacobi X (sBasis ⟨a, by omega⟩ ⟨a + d, by omega⟩) (eUnit ⟨a + d + 1, ha⟩ ⟨a + d + 1, ha⟩)
      exact eq_sub_of_add_eq' this.symm
    rw [hjac_tl, hjac_m, phi_sub]
    rw [ih a (by omega) X hX]
    rw [phi_brM_right_xGen g (brM X (sBasis ⟨a, by omega⟩ ⟨a + d, by omega⟩))
      (brM_symm hX (sBasis_transpose _ _)) ⟨a + d + 1, ha⟩]
    rw [phi_brM_right_xGen g X hX ⟨a + d + 1, ha⟩]
    have he_symm : (eUnit ⟨a + d + 1, ha⟩ ⟨a + d + 1, ha⟩).transpose =
        eUnit ⟨a + d + 1, ha⟩ ⟨a + d + 1, ha⟩ := by
      simpa [sBasis] using sBasis_transpose ⟨a + d + 1, ha⟩ ⟨a + d + 1, ha⟩
    rw [ih a (by omega) (brM X (eUnit ⟨a + d + 1, ha⟩ ⟨a + d + 1, ha⟩)) (brM_symm hX he_symm)]

-- Part 3: Symplectic transvections, Good matrices, and Gaussian elimination

private def transvM (k : Fin 8) (t : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  1 + t • (eUnit k k * omegaM)

private lemma transvM_transpose (k : Fin 8) (t : ℂ) :
    (transvM k t).transpose = 1 - t • (omegaM * eUnit k k) := by
  unfold transvM
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul,
      omegaM_transpose]
  have he : (eUnit k k).transpose = eUnit k k := by simpa [sBasis] using sBasis_transpose k k
  rw [he, Matrix.neg_mul, smul_neg, sub_eq_add_neg]

private lemma eUnit_omega_eUnit (k : Fin 8) : eUnit k k * omegaM * eUnit k k = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.zero_apply, eUnit_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · have h0 : omegaM k k = 0 := omegaM_eq_zero (by omega) (by omega)
      simp [h0]
    · intro r _ hrk; simp [hrk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro r _ hrk; simp [hrk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma transvM_mul_neg (k : Fin 8) (t : ℂ) : transvM k t * transvM k (-t) = 1 := by
  unfold transvM
  have hsq : (eUnit k k * omegaM) * (eUnit k k * omegaM) = 0 := by
    calc (eUnit k k * omegaM) * (eUnit k k * omegaM)
        = (eUnit k k * omegaM * eUnit k k) * omegaM := by simp only [Matrix.mul_assoc]
      _ = 0 * omegaM := by rw [eUnit_omega_eUnit]
      _ = 0 := by simp
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hsq, smul_zero, add_zero, neg_smul]
  abel

private lemma transvM_conj_eq (k : Fin 8) (t : ℂ) (A : Matrix (Fin 8) (Fin 8) ℂ) :
    transvM k t * A * (transvM k t).transpose =
      A + t • brM (eUnit k k) A + (t ^ 2 / 2) • brM (eUnit k k) (brM (eUnit k k) A) := by
  rw [transvM_transpose, transvM]
  have h0 : eUnit k k * omegaM * eUnit k k = 0 := eUnit_omega_eUnit k
  have hbr2 : brM (eUnit k k) (brM (eUnit k k) A) =
      (-2 : ℂ) • (eUnit k k * omegaM * A * omegaM * eUnit k k) := by
    unfold brM
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have h1 : eUnit k k * (omegaM * (eUnit k k * (omegaM * A))) = 0 := by
      have : eUnit k k * (omegaM * (eUnit k k * (omegaM * A))) =
          (eUnit k k * omegaM * eUnit k k) * (omegaM * A) := by simp only [Matrix.mul_assoc]
      rw [this, h0, Matrix.zero_mul]
    have h2 : A * (omegaM * (eUnit k k * (omegaM * eUnit k k))) = 0 := by
      have : A * (omegaM * (eUnit k k * (omegaM * eUnit k k))) =
          (A * omegaM) * (eUnit k k * omegaM * eUnit k k) := by simp only [Matrix.mul_assoc]
      rw [this, h0, Matrix.mul_zero]
    rw [h1, h2]
    rw [show (-2 : ℂ) • (eUnit k k * (omegaM * (A * (omegaM * eUnit k k)))) =
        -(eUnit k k * (omegaM * (A * (omegaM * eUnit k k))) +
          eUnit k k * (omegaM * (A * (omegaM * eUnit k k)))) by rw [neg_smul, two_smul]]
    abel
  rw [hbr2, smul_smul, show t ^ 2 / 2 * (-2 : ℂ) = -(t ^ 2) by ring]
  unfold brM
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, smul_sub, neg_smul, Matrix.mul_assoc, sq]
  abel

private lemma phi_transvection {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R)
    (k : Fin 8) (t : ℂ) (A : Matrix (Fin 8) (Fin 8) ℂ) (hA : A.transpose = A) :
    (1 + t • xGen g k) * phi g A * (1 - t • xGen g k) =
      phi g (transvM k t * A * (transvM k t).transpose) := by
  have he : (eUnit k k).transpose = eUnit k k := by simpa [sBasis] using sBasis_transpose k k
  have hphi_e : phi g (eUnit k k) = xGen g k := by
    have h := phi_sBasis g k k
    simpa [sBasis, xMat_diag] using h
  have hbr1 : commR (xGen g k) (phi g A) = phi g (brM (eUnit k k) A) := by
    rw [← hphi_e, phi_brM g (eUnit k k) A he hA]
  have hbr2 : commR (xGen g k) (commR (xGen g k) (phi g A)) =
      phi g (brM (eUnit k k) (brM (eUnit k k) A)) := by
    rw [hbr1, ← hphi_e, phi_brM g (eUnit k k) (brM (eUnit k k) A) he (brM_symm he hA)]
  have hsq : xGen g k * xGen g k = 0 := xGen_sq g k
  have htriple : commR (xGen g k) (commR (xGen g k) (phi g A)) =
      (-2 : ℂ) • (xGen g k * phi g A * xGen g k) := by
    have h1 : xGen g k * (xGen g k * phi g A) = 0 := by rw [← mul_assoc, hsq, zero_mul]
    have h2 : phi g A * (xGen g k * xGen g k) = 0 := by rw [hsq, mul_zero]
    simp only [commR, mul_sub, sub_mul, mul_assoc]
    rw [h1, h2]
    rw [show (-2 : ℂ) • (xGen g k * (phi g A * xGen g k)) =
        -(xGen g k * (phi g A * xGen g k) + xGen g k * (phi g A * xGen g k)) by
      rw [neg_smul, two_smul]]
    abel
  rw [transvM_conj_eq, phi_add, phi_add, phi_smul, phi_smul, ← hbr1, ← hbr2, htriple, smul_smul]
  rw [show t ^ 2 / 2 * (-2 : ℂ) = -(t ^ 2) by ring]
  simp only [commR, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, neg_smul, sq, mul_assoc]
  abel

private def Good {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R)
    (A : Matrix (Fin 8) (Fin 8) ℂ) : Prop :=
  A.transpose = A ∧ phi g A * phi g A * phi g A = -(phi g A)

private lemma good_base {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) :
    Good g (eUnit 0 0 + eUnit 1 1) := by
  refine ⟨?_, ?_⟩
  · have h0 : (eUnit 0 0).transpose = eUnit 0 0 := by simpa [sBasis] using sBasis_transpose 0 0
    have h1 : (eUnit 1 1).transpose = eUnit 1 1 := by simpa [sBasis] using sBasis_transpose 1 1
    rw [Matrix.transpose_add, h0, h1]
  · have h0 : phi g (eUnit 0 0) = xGen g 0 := by simpa [sBasis, xMat_diag] using phi_sBasis g 0 0
    have h1 : phi g (eUnit 1 1) = xGen g 1 := by simpa [sBasis, xMat_diag] using phi_sBasis g 1 1
    rw [phi_add, h0, h1]
    have sq0 := xGen_sq g 0
    have sq1 := xGen_sq g 1
    have adj01 : xGen g 0 * xGen g 1 * xGen g 0 = -xGen g 0 := xGen_adj g 0 1 (Or.inl rfl)
    have adj10 : xGen g 1 * xGen g 0 * xGen g 1 = -xGen g 1 := xGen_adj g 1 0 (Or.inr rfl)
    calc (xGen g 0 + xGen g 1) * (xGen g 0 + xGen g 1) * (xGen g 0 + xGen g 1)
        = (xGen g 0 * xGen g 0 + xGen g 0 * xGen g 1 + xGen g 1 * xGen g 0 + xGen g 1 * xGen g 1) *
            (xGen g 0 + xGen g 1) := by simp only [add_mul, mul_add]; abel
      _ = (xGen g 0 * xGen g 1 + xGen g 1 * xGen g 0) * (xGen g 0 + xGen g 1) := by
            rw [sq0, sq1]; simp
      _ = xGen g 0 * xGen g 1 * xGen g 0 + xGen g 0 * (xGen g 1 * xGen g 1) +
            xGen g 1 * (xGen g 0 * xGen g 0) + xGen g 1 * xGen g 0 * xGen g 1 := by
            simp only [add_mul, mul_add, mul_assoc]; abel
      _ = -(xGen g 0 + xGen g 1) := by rw [sq0, sq1, adj01, adj10]; simp; abel

private lemma good_transv {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R)
    (k : Fin 8) (t : ℂ) {A : Matrix (Fin 8) (Fin 8) ℂ} (hA : Good g A) :
    Good g (transvM k t * A * (transvM k t).transpose) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.1, Matrix.mul_assoc]
  · rw [← phi_transvection g k t A hA.1]
    have hinv : (1 - t • xGen g k) * (1 + t • xGen g k) = 1 := by
      have hsq := xGen_sq g k
      simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hsq, smul_zero, add_zero]
      abel
    set u := 1 + t • xGen g k
    set v := 1 - t • xGen g k
    set x := phi g A
    calc (u * x * v) * (u * x * v) * (u * x * v)
        = u * x * (v * u) * x * (v * u) * x * v := by simp only [mul_assoc]
      _ = u * (x * x * x) * v := by rw [hinv]; simp only [mul_one, one_mul, mul_assoc]
      _ = u * (-x) * v := by rw [hA.2]
      _ = -(u * x * v) := by simp

private def rank2 (u v : Fin 8 → ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of (fun i j => u i * u j + v i * v j)

private lemma rank2_transpose (u v : Fin 8 → ℂ) : (rank2 u v).transpose = rank2 u v := by
  ext i j; simp [rank2, mul_comm]

private lemma rank2_base : rank2 (Pi.single 0 1) (Pi.single 1 1) = eUnit 0 0 + eUnit 1 1 := by
  ext i j
  simp only [rank2, Matrix.of_apply, Matrix.add_apply, eUnit_apply, Pi.single_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma transvM_rank2 (k : Fin 8) (t : ℂ) (u v : Fin 8 → ℂ) :
    transvM k t * rank2 u v * (transvM k t).transpose =
      rank2 (Matrix.mulVec (transvM k t) u) (Matrix.mulVec (transvM k t) v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rank2, Matrix.of_apply, Matrix.mulVec, dotProduct]
  have h1 : ∀ a, (∑ b, transvM k t i b * (u b * u a + v b * v a)) * transvM k t j a =
      (∑ b, transvM k t i b * u b) * (transvM k t j a * u a) +
      (∑ b, transvM k t i b * v b) * (transvM k t j a * v a) := by
    intro a
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> (apply Finset.sum_congr rfl; intro b _; ring)
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma good_rank2_of_transv {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R)
    (k : Fin 8) (t : ℂ) {u v : Fin 8 → ℂ}
    (h : Good g (rank2 (Matrix.mulVec (transvM k t) u) (Matrix.mulVec (transvM k t) v))) :
    Good g (rank2 u v) := by
  have h2 := good_transv g k (-t) h
  rw [transvM_rank2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h2
  have hinv : transvM k (-t) * transvM k t = 1 := by
    simpa using transvM_mul_neg k (-t)
  rw [hinv, Matrix.one_mulVec, Matrix.one_mulVec] at h2
  exact h2

private lemma transvM_mulVec_apply (k : Fin 8) (t : ℂ) (u : Fin 8 → ℂ) (i : Fin 8) :
    Matrix.mulVec (transvM k t) u i = u i + if i = k then t * Matrix.mulVec omegaM u k else 0 := by
  simp only [transvM, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, eUnit_apply]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_eq_single i]
    · simp [mul_comm, mul_left_comm, mul_assoc]
    · intro r _ hri; simp [hri]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [hik, ↓reduceIte]
    have h0 : ∀ j, (∑ r : Fin 8, (if i = k ∧ r = k then (1 : ℂ) else 0) * omegaM r j) = 0 := by
      intro j; apply Finset.sum_eq_zero; intro r _; simp [hik]
    simp [h0]

private lemma omegaM_mulVec_apply (u : Fin 8 → ℂ) (k : Fin 8) :
    Matrix.mulVec omegaM u k =
      (if h : k.val + 1 < 8 then u ⟨k.val + 1, h⟩ else 0) -
      (if h : 0 < k.val then u ⟨k.val - 1, by omega⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin 8, omegaM k j * u j =
      (if k.val + 1 = j.val then u j else 0) - (if j.val + 1 = k.val then u j else 0) := by
    intro j
    rw [omegaM_apply]
    by_cases h1 : k.val + 1 = j.val
    · have h2 : ¬(j.val + 1 = k.val) := by omega
      simp [h1, h2]
    · by_cases h2 : j.val + 1 = k.val
      · simp [h1, h2]
      · simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  · by_cases h : k.val + 1 < 8
    · rw [dif_pos h, Finset.sum_eq_single ⟨k.val + 1, h⟩]
      · simp
      · intro j _ hj; rw [if_neg]; intro heq; exact hj (Fin.ext heq.symm)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dif_neg h]; apply Finset.sum_eq_zero; intro j _; rw [if_neg]; omega
  · by_cases h : 0 < k.val
    · rw [dif_pos h, Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
      · simp [show k.val - 1 + 1 = k.val by omega]
      · intro j _ hj; rw [if_neg]; intro heq; exact hj (Fin.ext (by dsimp; omega))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dif_neg h]; apply Finset.sum_eq_zero; intro j _; rw [if_neg]; omega

private lemma transvM_preserves_omega (k : Fin 8) (t : ℂ) (u v : Fin 8 → ℂ) :
    dotProduct (Matrix.mulVec (transvM k t) u) (Matrix.mulVec omegaM (Matrix.mulVec (transvM k t) v)) =
      dotProduct u (Matrix.mulVec omegaM v) := by
  have hM : (transvM k t).transpose * omegaM * transvM k t = omegaM := by
    rw [transvM_transpose, transvM]
    have h0 : eUnit k k * omegaM * eUnit k k = 0 := eUnit_omega_eUnit k
    have h2 : omegaM * eUnit k k * omegaM * (eUnit k k * omegaM) = 0 := by
      calc omegaM * eUnit k k * omegaM * (eUnit k k * omegaM)
          = omegaM * (eUnit k k * omegaM * eUnit k k) * omegaM := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0]; simp
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    have h2' : omegaM * (eUnit k k * (omegaM * (eUnit k k * omegaM))) = 0 := by
      simpa only [Matrix.mul_assoc] using h2
    rw [h2', smul_zero, sub_zero, sub_add_cancel]
  have hadj : ∀ (A : Matrix (Fin 8) (Fin 8) ℂ) (x y : Fin 8 → ℂ),
      dotProduct (Matrix.mulVec A x) y = dotProduct x (Matrix.mulVec A.transpose y) := by
    intro A x y
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  calc dotProduct (Matrix.mulVec (transvM k t) u) (Matrix.mulVec omegaM (Matrix.mulVec (transvM k t) v))
      = dotProduct u (Matrix.mulVec (transvM k t).transpose (Matrix.mulVec omegaM (Matrix.mulVec (transvM k t) v))) :=
          hadj _ _ _
    _ = dotProduct u (Matrix.mulVec ((transvM k t).transpose * omegaM * transvM k t) v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct u (Matrix.mulVec omegaM v) := by rw [hM]

-- Helper: clear coordinates of u from index m down to 1 (assuming m <= 5, u i = 0 for i > m, and v 7 = 0 stays 0)
private lemma good_clear_u_from_5 {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) :
    ∀ (m : ℕ) (hm : m ≤ 5) (u v : Fin 8 → ℂ),
      (∀ i : Fin 8, m < i.val → u i = 0) →
      v 7 = 0 →
      dotProduct u (Matrix.mulVec omegaM v) = 1 →
      (∀ (u' v' : Fin 8 → ℂ), (∀ i : Fin 8, 0 < i.val → u' i = 0) → v' 7 = 0 →
        dotProduct u' (Matrix.mulVec omegaM v') = 1 → Good g (rank2 u' v')) →
      Good g (rank2 u v) := by
  intro m
  induction m with
  | zero =>
    intro _ u v hu hv7 huv hbase
    exact hbase u v hu hv7 huv
  | succ m ih =>
    intro hm u v hu hv7 huv hbase
    let k : Fin 8 := ⟨m + 1, by omega⟩
    let k1 : Fin 8 := ⟨m, by omega⟩
    let k2 : Fin 8 := ⟨m + 2, by omega⟩
    -- Notice k <= 5, k1 <= 4, k2 <= 6, so ALL of k, k1, k2 are < 7 (never touch v 7 = 0)!
    have hv7_fix : ∀ (j : Fin 8) (t : ℂ) (w : Fin 8 → ℂ), j.val < 7 → w 7 = 0 →
        Matrix.mulVec (transvM j t) w 7 = 0 := by
      intro j t w hj hw7
      rw [transvM_mulVec_apply, if_neg (by intro he; have := congr_arg Fin.val he; dsimp at this; omega), hw7, add_zero]
    -- Sub-helper: kill u k when u k1 ≠ 0
    have kill_when_nz : ∀ (u0 v0 : Fin 8 → ℂ),
        (∀ i : Fin 8, m + 1 < i.val → u0 i = 0) → v0 7 = 0 →
        dotProduct u0 (Matrix.mulVec omegaM v0) = 1 → u0 k1 ≠ 0 → Good g (rank2 u0 v0) := by
      intro u0 v0 hu0 hv0 huv0 hk1_nz
      let t : ℂ := u0 k / u0 k1
      apply good_rank2_of_transv g k t
      apply ih (by omega) _ _ _ (hv7_fix k t v0 (by dsimp [k]; omega) hv0)
        (by rw [transvM_preserves_omega]; exact huv0) hbase
      intro i hi
      rw [transvM_mulVec_apply]
      by_cases hik : i = k
      · subst hik
        rw [if_pos rfl, omegaM_mulVec_apply]
        have hr : (if h : k.val + 1 < 8 then u0 ⟨k.val + 1, h⟩ else 0) = 0 := by
          rw [dif_pos (by dsimp [k]; omega)]; exact hu0 ⟨k.val + 1, by dsimp [k]; omega⟩ (by dsimp [k]; omega)
        have hl : (if h : 0 < k.val then u0 ⟨k.val - 1, by omega⟩ else 0) = u0 k1 := by
          rw [dif_pos (by dsimp [k]; omega)]; rfl
        rw [hr, hl, zero_sub]
        dsimp only [t]; field_simp [hk1_nz]; ring
      · rw [if_neg hik, add_zero]
        exact hu0 i (by have : i.val ≠ m + 1 := fun h => hik (Fin.ext h); omega)
    by_cases huk : u k = 0
    · apply ih (by omega) u v _ hv7 huv hbase
      intro i hi
      by_cases heq : i.val = m + 1
      · rw [show i = k from Fin.ext heq, huk]
      · exact hu i (by omega)
    · by_cases huk1 : u k1 = 0
      · -- u k ≠ 0 and u k1 = 0. Check (omegaM *ᵥ u) k1:
        by_cases hom : Matrix.mulVec omegaM u k1 = 0
        · -- Use 3-step negator (k2, 1), (k, 2), (k2, 1) to negate u k while preserving all other coords!
          apply good_rank2_of_transv g k2 1
          apply good_rank2_of_transv g k 2
          apply good_rank2_of_transv g k2 1
          set u1 := Matrix.mulVec (transvM k2 1) u
          set u2 := Matrix.mulVec (transvM k 2) u1
          set u3 := Matrix.mulVec (transvM k2 1) u2
          set v1 := Matrix.mulVec (transvM k2 1) v
          set v2 := Matrix.mulVec (transvM k 2) v1
          set v3 := Matrix.mulVec (transvM k2 1) v2
          have hu3_eq : ∀ i : Fin 8, u3 i = if i = k then -u k else u i := by
            intro i
            have hu1_at : ∀ j : Fin 8, u1 j = if j = k2 then -u k else u j := by
              intro j
              dsimp only [u1]; rw [transvM_mulVec_apply]
              by_cases hj : j = k2
              · subst hj
                rw [if_pos rfl, if_pos rfl, omegaM_mulVec_apply]
                have h0 : u k2 = 0 := hu k2 (by dsimp [k2]; omega)
                have hr : (if h : k2.val + 1 < 8 then u ⟨k2.val + 1, h⟩ else 0) = 0 := by
                  split_ifs with hlt
                  · exact hu ⟨k2.val + 1, hlt⟩ (by dsimp [k2]; omega)
                  · rfl
                have hl : (if h : 0 < k2.val then u ⟨k2.val - 1, by omega⟩ else 0) = u k := by
                  rw [dif_pos (by dsimp [k2]; omega)]; rfl
                rw [h0, hr, hl]; ring
              · rw [if_neg hj, if_neg hj, add_zero]
            have hu2_at : ∀ j : Fin 8, u2 j = if j = k then -u k else if j = k2 then -u k else u j := by
              intro j
              dsimp only [u2]; rw [transvM_mulVec_apply]
              by_cases hj : j = k
              · subst hj
                rw [if_pos rfl, if_pos rfl, omegaM_mulVec_apply]
                have hk_ne_k2 : k ≠ k2 := by intro h; have := congr_arg Fin.val h; dsimp [k, k2] at this; omega
                rw [hu1_at k, if_neg hk_ne_k2]
                have hr : (if h : k.val + 1 < 8 then u1 ⟨k.val + 1, h⟩ else 0) = -u k := by
                  rw [dif_pos (by dsimp [k]; omega)]
                  have heq : (⟨k.val + 1, by dsimp [k]; omega⟩ : Fin 8) = k2 := Fin.ext rfl
                  rw [heq, hu1_at k2, if_pos rfl]
                have hl : (if h : 0 < k.val then u1 ⟨k.val - 1, by omega⟩ else 0) = 0 := by
                  rw [dif_pos (by dsimp [k]; omega)]
                  have heq : (⟨k.val - 1, by omega⟩ : Fin 8) = k1 := Fin.ext (by simp [k, k1])
                  have hk1_ne_k2 : k1 ≠ k2 := by intro h; have := congr_arg Fin.val h; dsimp [k1, k2] at this; omega
                  rw [heq, hu1_at k1, if_neg hk1_ne_k2, huk1]
                rw [hr, hl]; ring
              · rw [if_neg hj, if_neg hj, add_zero, hu1_at j]
            dsimp only [u3]; rw [transvM_mulVec_apply]
            by_cases hi : i = k2
            · subst hi
              have hk2_ne_k : k2 ≠ k := by intro h; have := congr_arg Fin.val h; dsimp [k, k2] at this; omega
              rw [if_pos rfl, if_neg hk2_ne_k, hu2_at k2, if_neg hk2_ne_k, if_pos rfl, omegaM_mulVec_apply]
              have hr : (if h : k2.val + 1 < 8 then u2 ⟨k2.val + 1, h⟩ else 0) = 0 := by
                split_ifs with hlt
                · rw [hu2_at]
                  have hne1 : (⟨k2.val + 1, hlt⟩ : Fin 8) ≠ k := by intro h; have := congr_arg Fin.val h; dsimp [k, k2] at this; omega
                  have hne2 : (⟨k2.val + 1, hlt⟩ : Fin 8) ≠ k2 := by intro h; have := congr_arg Fin.val h; dsimp [k2] at this; omega
                  rw [if_neg hne1, if_neg hne2]; exact hu _ (by dsimp [k2]; omega)
                · rfl
              have hl : (if h : 0 < k2.val then u2 ⟨k2.val - 1, by omega⟩ else 0) = -u k := by
                rw [dif_pos (by dsimp [k2]; omega)]
                have heq : (⟨k2.val - 1, by omega⟩ : Fin 8) = k := Fin.ext (by simp [k, k2])
                rw [heq, hu2_at k, if_pos rfl]
              rw [hr, hl, hu k2 (by dsimp [k2]; omega)]; ring
            · rw [if_neg hi, add_zero, hu2_at i]
              by_cases hik : i = k
              · simp [hik]
              · simp [hik, hi]
          -- Now (omegaM *ᵥ u3) k1 = -u k - u (m-1) = -2 * u k ≠ 0!
          have hom3 : Matrix.mulVec omegaM u3 k1 ≠ 0 := by
            have hdiff : Matrix.mulVec omegaM u3 k1 - Matrix.mulVec omegaM u k1 = -2 * u k := by
              rw [omegaM_mulVec_apply, omegaM_mulVec_apply]
              have hr3 : (if h : k1.val + 1 < 8 then u3 ⟨k1.val + 1, h⟩ else 0) = -u k := by
                rw [dif_pos (by dsimp [k1]; omega)]
                have heq : (⟨k1.val + 1, by dsimp [k1]; omega⟩ : Fin 8) = k := Fin.ext rfl
                rw [heq, hu3_eq k, if_pos rfl]
              have hr0 : (if h : k1.val + 1 < 8 then u ⟨k1.val + 1, h⟩ else 0) = u k := by
                rw [dif_pos (by dsimp [k1]; omega)]
              have hl : (if h : 0 < k1.val then u3 ⟨k1.val - 1, by omega⟩ else 0) =
                  (if h : 0 < k1.val then u ⟨k1.val - 1, by omega⟩ else 0) := by
                split_ifs with hlt
                · rw [hu3_eq, if_neg]; intro h; have := congr_arg Fin.val h; dsimp [k, k1] at this; omega
                · rfl
              rw [hr3, hr0, hl]; ring
            rw [hom, sub_zero] at hdiff
            rw [hdiff]
            exact mul_ne_zero (by norm_num) huk
          -- Now apply transvM k1 1 to make u4 k1 ≠ 0!
          apply good_rank2_of_transv g k1 1
          apply kill_when_nz
          · intro i hi
            rw [transvM_mulVec_apply, if_neg (by intro h; have := congr_arg Fin.val h; dsimp [k1] at this; omega), add_zero]
            rw [hu3_eq, if_neg (by intro h; have := congr_arg Fin.val h; dsimp [k] at this; omega)]
            exact hu i hi
          · exact hv7_fix k1 1 v3 (by dsimp [k1]; omega)
              (hv7_fix k2 1 v2 (by dsimp [k2]; omega)
                (hv7_fix k 2 v1 (by dsimp [k]; omega)
                  (hv7_fix k2 1 v (by dsimp [k2]; omega) hv7)))
          · simp only [u3, u2, u1, v3, v2, v1, transvM_preserves_omega]; exact huv
          · rw [transvM_mulVec_apply, if_pos rfl, hu3_eq k1,
              if_neg (by intro h; have := congr_arg Fin.val h; dsimp [k, k1] at this; omega), huk1, zero_add, one_mul]
            exact hom3
        · -- (omegaM *ᵥ u) k1 ≠ 0: apply transvM k1 1 directly!
          apply good_rank2_of_transv g k1 1
          apply kill_when_nz
          · intro i hi
            rw [transvM_mulVec_apply, if_neg (by intro h; have := congr_arg Fin.val h; dsimp [k1] at this; omega), add_zero]
            exact hu i hi
          · exact hv7_fix k1 1 v (by dsimp [k1]; omega) hv7
          · rw [transvM_preserves_omega]; exact huv
          · rw [transvM_mulVec_apply, if_pos rfl, huk1, zero_add, one_mul]; exact hom
      · exact kill_when_nz u v hu hv7 huv huk1

-- Helper: clear v from m down to 2 (m <= 6, v i = 0 for i > m, u i = 0 for i > 0)
private lemma good_clear_v_from_6 {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) :
    ∀ (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 6) (u v : Fin 8 → ℂ),
      (∀ i : Fin 8, 0 < i.val → u i = 0) →
      (∀ i : Fin 8, m < i.val → v i = 0) →
      dotProduct u (Matrix.mulVec omegaM v) = 1 →
      Good g (rank2 u v) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro hm u v hu hv huv
    by_cases hm0 : m = 0
    · -- Base case m + 1 = 1: u = c • e_0, v = v_0 e_0 + c⁻¹ e_1!
      subst hm0
      have hc : u 0 * v 1 = 1 := by
        have hdot : dotProduct u (Matrix.mulVec omegaM v) = u 0 * v 1 := by
          simp only [dotProduct]
          rw [Finset.sum_eq_single (0 : Fin 8)]
          · rw [omegaM_mulVec_apply]; simp
          · intro i _ hi0; rw [hu i (Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))), zero_mul]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        rw [← hdot, huv]
      have hu0_nz : u 0 ≠ 0 := left_ne_zero_of_mul_eq_one hc
      have hv1_nz : v 1 ≠ 0 := right_ne_zero_of_mul_eq_one hc
      -- Step 1: kill v 0 via transvM 0 (-v 0 / v 1)
      apply good_rank2_of_transv g 0 (-v 0 / v 1)
      set u1 := Matrix.mulVec (transvM 0 (-v 0 / v 1)) u
      set v1 := Matrix.mulVec (transvM 0 (-v 0 / v 1)) v
      have hu1 : u1 = u 0 • Pi.single 0 1 := by
        ext i; dsimp only [u1]; rw [transvM_mulVec_apply]; simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases hi : i = 0
        · subst hi; simp [omegaM_mulVec_apply, hu 1 (by decide)]
        · have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
          simp [hi, hu i hpos]
      have hv1 : v1 = (u 0)⁻¹ • Pi.single 1 1 := by
        ext i; dsimp only [v1]; rw [transvM_mulVec_apply]; simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases hi0 : i = 0
        · subst hi0
          have hv_om : Matrix.mulVec omegaM v 0 = v 1 := by simp [omegaM_mulVec_apply]
          rw [if_pos rfl, if_neg (by decide), mul_zero, hv_om]
          field_simp [hv1_nz]; ring
        · by_cases hi1 : i = 1
          · subst hi1; rw [if_neg hi0, if_pos rfl, add_zero, mul_one]; exact eq_inv_of_mul_eq_one_right hc
          · have hgt : 0 + 1 < i.val := by
              have h0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
              have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
              omega
            simp [hi0, hi1, hv i hgt]
      -- Step 2: rescale (c e_0, c⁻¹ e_1) to (e_0, e_1) via (1, -c⁻¹), (0, 1 - c), (1, 1), (0, (c - 1)/c)
      let c := u 0
      apply good_rank2_of_transv g 1 (-c⁻¹)
      apply good_rank2_of_transv g 0 (1 - c)
      apply good_rank2_of_transv g 1 1
      apply good_rank2_of_transv g 0 ((c - 1) / c)
      have hfinal : rank2
          (Matrix.mulVec (transvM 0 ((c - 1) / c)) (Matrix.mulVec (transvM 1 1)
            (Matrix.mulVec (transvM 0 (1 - c)) (Matrix.mulVec (transvM 1 (-c⁻¹)) u1))))
          (Matrix.mulVec (transvM 0 ((c - 1) / c)) (Matrix.mulVec (transvM 1 1)
            (Matrix.mulVec (transvM 0 (1 - c)) (Matrix.mulVec (transvM 1 (-c⁻¹)) v1)))) =
          eUnit 0 0 + eUnit 1 1 := by
        rw [← rank2_base]; congr 1
        · ext i; rw [hu1]; simp only [transvM_mulVec_apply, omegaM_mulVec_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          fin_cases i <;> simp [c] <;> field_simp [hu0_nz] <;> ring
        · ext i; rw [hv1]; simp only [transvM_mulVec_apply, omegaM_mulVec_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          fin_cases i <;> simp [c] <;> field_simp [hu0_nz] <;> ring
      rw [hfinal]
      exact good_base g
    · -- Inductive step: m >= 1, m + 1 >= 2, m + 1 <= 6, so k >= 2, k1 >= 1, k2 <= 7!
      -- Wait: k1 = m >= 1! If m = 1, transvM k1 = transvM 1 DOES touch u 0? NO! (omegaM *ᵥ u) 1 = -u 0 ≠ 0!
      -- WAIT: transvM 1 DOES touch u 1! So for m = 1 (k = 2), we MUST NOT use transvM 1!
      -- Fortunately, for k = 2, v 1 = (u 0)⁻¹ ≠ 0 ALREADY!! So we NEVER need transvM 1!!
      let k : Fin 8 := ⟨m + 1, by omega⟩
      let k1 : Fin 8 := ⟨m, by omega⟩
      let k2 : Fin 8 := ⟨m + 2, by omega⟩
      have hu_fix : ∀ (j : Fin 8) (t : ℂ) (w : Fin 8 → ℂ), 2 ≤ j.val →
          (∀ i : Fin 8, 0 < i.val → w i = 0) →
          ∀ i : Fin 8, 0 < i.val → Matrix.mulVec (transvM j t) w i = 0 := by
        intro j t w hj hw i hi
        rw [transvM_mulVec_apply]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, omegaM_mulVec_apply, hw i hi, zero_add]
          have hr : (if h : i.val + 1 < 8 then w ⟨i.val + 1, h⟩ else 0) = 0 := by
            split_ifs with hlt; exact hw _ (by dsimp; omega); rfl
          have hl : (if h : 0 < i.val then w ⟨i.val - 1, by omega⟩ else 0) = 0 := by
            rw [dif_pos hi]; exact hw _ (by dsimp; omega)
          rw [hr, hl]; simp
        · rw [if_neg hij, add_zero]; exact hw i hi
      have kill_v_when_nz : ∀ (u0 v0 : Fin 8 → ℂ),
          (∀ i : Fin 8, 0 < i.val → u0 i = 0) →
          (∀ i : Fin 8, m + 1 < i.val → v0 i = 0) →
          dotProduct u0 (Matrix.mulVec omegaM v0) = 1 → v0 k1 ≠ 0 → Good g (rank2 u0 v0) := by
        intro u0 v0 hu0 hv0 huv0 hk1_nz
        let t : ℂ := v0 k / v0 k1
        apply good_rank2_of_transv g k t
        apply ih (by omega) _ _ (hu_fix k t u0 (by dsimp [k]; omega) hu0) _
          (by rw [transvM_preserves_omega]; exact huv0)
        intro i hi
        rw [transvM_mulVec_apply]
        by_cases hik : i = k
        · subst hik
          rw [if_pos rfl, omegaM_mulVec_apply]
          have hr : (if h : k.val + 1 < 8 then v0 ⟨k.val + 1, h⟩ else 0) = 0 := by
            rw [dif_pos (by dsimp [k]; omega)]; exact hv0 _ (by dsimp [k]; omega)
          have hl : (if h : 0 < k.val then v0 ⟨k.val - 1, by omega⟩ else 0) = v0 k1 := by
            rw [dif_pos (by dsimp [k]; omega)]; rfl
          rw [hr, hl, zero_sub]; dsimp only [t]; field_simp [hk1_nz]; ring
        · rw [if_neg hik, add_zero]
          exact hv0 i (by have : i.val ≠ m + 1 := fun h => hik (Fin.ext h); omega)
      by_cases hvk : v k = 0
      · apply ih (by omega) u v hu _ huv
        intro i hi
        by_cases heq : i.val = m + 1
        · rw [show i = k from Fin.ext heq, hvk]
        · exact hv i (by omega)
      · by_cases hvk1 : v k1 = 0
        · -- Note m ≠ 1 because if m = 1, k1 = 1 and v 1 ≠ 0 from u ⬝ᵥ (Ω v) = 1!
          have hm1 : m ≠ 1 := by
            intro hm1; subst hm1
            have hdot : dotProduct u (Matrix.mulVec omegaM v) = u 0 * v 1 := by
              simp only [dotProduct]
              rw [Finset.sum_eq_single (0 : Fin 8)]
              · rw [omegaM_mulVec_apply]; simp
              · intro i _ hi0; rw [hu i (Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))), zero_mul]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            rw [hdot, show v 1 = v k1 from rfl, hvk1, mul_zero] at huv
            exact zero_ne_one huv
          -- So k1.val = m >= 2! Hence ALL of k1, k, k2 have val >= 2 (fix u)!
          by_cases hom : Matrix.mulVec omegaM v k1 = 0
          · apply good_rank2_of_transv g k2 1
            apply good_rank2_of_transv g k 2
            apply good_rank2_of_transv g k2 1
            set v1 := Matrix.mulVec (transvM k2 1) v
            set v2 := Matrix.mulVec (transvM k 2) v1
            set v3 := Matrix.mulVec (transvM k2 1) v2
            set u1 := Matrix.mulVec (transvM k2 1) u
            set u2 := Matrix.mulVec (transvM k 2) u1
            set u3 := Matrix.mulVec (transvM k2 1) u2
            have hv3_eq : ∀ i : Fin 8, v3 i = if i = k then -v k else v i := by
              intro i
              have hv1_at : ∀ j : Fin 8, v1 j = if j = k2 then -v k else v j := by
                intro j; dsimp only [v1]; rw [transvM_mulVec_apply]
                by_cases hj : j = k2
                · subst hj; rw [if_pos rfl, if_pos rfl, omegaM_mulVec_apply]
                  have h0 : v k2 = 0 := hv k2 (by dsimp [k2]; omega)
                  have hr : (if h : k2.val + 1 < 8 then v ⟨k2.val + 1, h⟩ else 0) = 0 := by
                    split_ifs with hlt; exact hv _ (by dsimp [k2]; omega); rfl
                  have hl : (if h : 0 < k2.val then v ⟨k2.val - 1, by omega⟩ else 0) = v k := by
                    rw [dif_pos (by dsimp [k2]; omega)]; rfl
                  rw [h0, hr, hl]; ring
                · rw [if_neg hj, if_neg hj, add_zero]
              have hv2_at : ∀ j : Fin 8, v2 j = if j = k then -v k else if j = k2 then -v k else v j := by
                intro j; dsimp only [v2]; rw [transvM_mulVec_apply]
                by_cases hj : j = k
                · subst hj; rw [if_pos rfl, if_pos rfl, omegaM_mulVec_apply]
                  have hk_ne_k2 : k ≠ k2 := by intro h; have := congr_arg Fin.val h; dsimp [k, k2] at this; omega
                  rw [hv1_at k, if_neg hk_ne_k2]
                  have hr : (if h : k.val + 1 < 8 then v1 ⟨k.val + 1, h⟩ else 0) = -v k := by
                    rw [dif_pos (by dsimp [k]; omega)]
                    have heq : (⟨k.val + 1, by dsimp [k]; omega⟩ : Fin 8) = k2 := Fin.ext rfl
                    rw [heq, hv1_at k2, if_pos rfl]
                  have hl : (if h : 0 < k.val then v1 ⟨k.val - 1, by omega⟩ else 0) = 0 := by
                    rw [dif_pos (by dsimp [k]; omega)]
                    have heq : (⟨k.val - 1, by omega⟩ : Fin 8) = k1 := Fin.ext rfl
                    have hk1_ne_k2 : k1 ≠ k2 := by intro h; have := congr_arg Fin.val h; dsimp [k1, k2] at this; omega
                    rw [heq, hv1_at k1, if_neg hk1_ne_k2, hvk1]
                  rw [hr, hl]; ring
                · rw [if_neg hj, if_neg hj, add_zero, hv1_at j]
              dsimp only [v3]; rw [transvM_mulVec_apply]
              by_cases hi : i = k2
              · subst hi
                have hk2_ne_k : k2 ≠ k := by intro h; have := congr_arg Fin.val h; dsimp [k, k2] at this; omega
                rw [if_pos rfl, if_neg hk2_ne_k, hv2_at k2, if_neg hk2_ne_k, if_pos rfl, omegaM_mulVec_apply]
                have hr : (if h : k2.val + 1 < 8 then v2 ⟨k2.val + 1, h⟩ else 0) = 0 := by
                  split_ifs with hlt
                  · rw [hv2_at]
                    have hne1 : (⟨k2.val + 1, hlt⟩ : Fin 8) ≠ k := by intro h; have := congr_arg Fin.val h; dsimp [k, k2] at this; omega
                    have hne2 : (⟨k2.val + 1, hlt⟩ : Fin 8) ≠ k2 := by intro h; have := congr_arg Fin.val h; dsimp [k2] at this; omega
                    rw [if_neg hne1, if_neg hne2]; exact hv _ (by dsimp [k2]; omega)
                  · rfl
                have hl : (if h : 0 < k2.val then v2 ⟨k2.val - 1, by omega⟩ else 0) = -v k := by
                  rw [dif_pos (by dsimp [k2]; omega)]
                  have heq : (⟨k2.val - 1, by omega⟩ : Fin 8) = k := Fin.ext rfl
                  rw [heq, hv2_at k, if_pos rfl]
                rw [hr, hl, hv k2 (by dsimp [k2]; omega)]; ring
              · rw [if_neg hi, add_zero, hv2_at i]
                by_cases hik : i = k
                · simp [hik]
                · simp [hik, hi]
            have hom3 : Matrix.mulVec omegaM v3 k1 ≠ 0 := by
              have hdiff : Matrix.mulVec omegaM v3 k1 - Matrix.mulVec omegaM v k1 = -2 * v k := by
                rw [omegaM_mulVec_apply, omegaM_mulVec_apply]
                have hr3 : (if h : k1.val + 1 < 8 then v3 ⟨k1.val + 1, h⟩ else 0) = -v k := by
                  rw [dif_pos (by dsimp [k1]; omega)]
                  have heq : (⟨k1.val + 1, by dsimp [k1]; omega⟩ : Fin 8) = k := Fin.ext rfl
                  rw [heq, hv3_eq k, if_pos rfl]
                have hr0 : (if h : k1.val + 1 < 8 then v ⟨k1.val + 1, h⟩ else 0) = v k := by
                  rw [dif_pos (by dsimp [k1]; omega)]
                have hl : (if h : 0 < k1.val then v3 ⟨k1.val - 1, by omega⟩ else 0) =
                    (if h : 0 < k1.val then v ⟨k1.val - 1, by omega⟩ else 0) := by
                  split_ifs with hlt
                  · rw [hv3_eq, if_neg]; intro h; have := congr_arg Fin.val h; dsimp [k, k1] at this; omega
                  · rfl
                rw [hr3, hr0, hl]; ring
              rw [hom, sub_zero] at hdiff; rw [hdiff]; exact mul_ne_zero (by norm_num) hvk
            apply good_rank2_of_transv g k1 1
            apply kill_v_when_nz
            · exact hu_fix k1 1 u3 (by dsimp [k1]; omega)
                (hu_fix k2 1 u2 (by dsimp [k2]; omega)
                  (hu_fix k 2 u1 (by dsimp [k]; omega)
                    (hu_fix k2 1 u (by dsimp [k2]; omega) hu)))
            · intro i hi
              rw [transvM_mulVec_apply, if_neg (by intro h; have := congr_arg Fin.val h; dsimp [k1] at this; omega), add_zero]
              rw [hv3_eq, if_neg (by intro h; have := congr_arg Fin.val h; dsimp [k] at this; omega)]
              exact hv i hi
            · simp only [u3, u2, u1, v3, v2, v1, transvM_preserves_omega]; exact huv
            · rw [transvM_mulVec_apply, if_pos rfl, hv3_eq k1,
                if_neg (by intro h; have := congr_arg Fin.val h; dsimp [k, k1] at this; omega), hvk1, zero_add, one_mul]
              exact hom3
          · apply good_rank2_of_transv g k1 1
            apply kill_v_when_nz
            · exact hu_fix k1 1 u (by dsimp [k1]; omega) hu
            · intro i hi
              rw [transvM_mulVec_apply, if_neg (by intro h; have := congr_arg Fin.val h; dsimp [k1] at this; omega), add_zero]
              exact hv i hi
            · rw [transvM_preserves_omega]; exact huv
            · rw [transvM_mulVec_apply, if_pos rfl, hvk1, zero_add, one_mul]; exact hom
        · exact kill_v_when_nz u v hu hv huv hvk1

-- Step 2.5 + combining u-clearing and v-clearing for our even/odd eigenmodes!
private lemma good_of_even_odd_pair {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R)
    (u v : Fin 8 → ℂ)
    (hu7 : u 7 = 0) (hu5 : u 5 = 0) (hu6 : u 6 ≠ 0)
    (hv6 : v 6 = 0) (hv4 : v 4 = 0) (hv75 : v 7 ≠ v 5)
    (huv : dotProduct u (Matrix.mulVec omegaM v) = 1) :
    Good g (rank2 u v) := by
  have finish_from_u6_v6 : ∀ (u0 v0 : Fin 8 → ℂ),
      u0 7 = 0 → u0 6 = 0 → v0 6 ≠ 0 →
      dotProduct u0 (Matrix.mulVec omegaM v0) = 1 → Good g (rank2 u0 v0) := by
    intro u0 v0 hu07 hu06 hv06 huv0
    apply good_rank2_of_transv g 7 (v0 7 / v0 6)
    apply good_clear_u_from_5 g 5 (le_refl 5)
    · intro i hi
      rw [transvM_mulVec_apply]
      have : i = 7 ∨ i = 6 := by omega
      rcases this with rfl | rfl
      · simp [omegaM_mulVec_apply, hu07, hu06]
      · simp [hu06]
    · rw [transvM_mulVec_apply, if_pos rfl, omegaM_mulVec_apply]
      simp; field_simp [hv06]; ring
    · rw [transvM_preserves_omega]; exact huv0
    · intro u' v' hu' hv'7 huv'
      apply good_clear_v_from_6 g 6 ⟨by omega, by omega⟩ u' v' hu' _ huv'
      intro i hi
      have : i = 7 := Fin.ext (by omega)
      rw [this, hv'7]
  by_cases h64 : u 6 = u 4
  · -- Apply 3-step negator (7, 1), (6, 2), (7, 1), then (5, 1), then (6, 1/2)
    apply good_rank2_of_transv g 7 1
    apply good_rank2_of_transv g 6 2
    apply good_rank2_of_transv g 7 1
    apply good_rank2_of_transv g 5 1
    apply good_rank2_of_transv g 6 (1 / 2)
    apply finish_from_u6_v6
    · simp only [transvM_mulVec_apply, omegaM_mulVec_apply]
      simp [hu7, hu5, h64]; ring
    · simp only [transvM_mulVec_apply, omegaM_mulVec_apply]
      simp [hu7, hu5, h64]; ring
    · simp only [transvM_mulVec_apply, omegaM_mulVec_apply]
      simp [hv6, hv4]
      intro h0; apply hv75; linear_combination 2 * h0
    · simp only [transvM_preserves_omega]; exact huv
  · -- Apply (5, 1), then (6, u 6 / (u 6 - u 4))
    have hdiff : u 6 - u 4 ≠ 0 := sub_ne_zero.mpr h64
    apply good_rank2_of_transv g 5 1
    apply good_rank2_of_transv g 6 (u 6 / (u 6 - u 4))
    apply finish_from_u6_v6
    · simp only [transvM_mulVec_apply, omegaM_mulVec_apply]
      simp [hu7, hu5]
    · simp only [transvM_mulVec_apply, omegaM_mulVec_apply]
      simp [hu7, hu5]; field_simp [hdiff]; ring
    · simp only [transvM_mulVec_apply, omegaM_mulVec_apply]
      simp [hv6, hv4]; exact ⟨⟨hu6, hdiff⟩, sub_ne_zero.mpr hv75⟩
    · simp only [transvM_preserves_omega]; exact huv

-- Part 4: Explicit eigenmodes of omegaM, commuting H_k with H_k^3 = w_k^2 H_k, and disproof

private noncomputable def omVal (k : Fin 4) : ℝ :=
  2 * Real.cos (((k.val + 1 : ℕ) : ℝ) * Real.pi / 9)

private lemma omVal_pos (k : Fin 4) : 0 < omVal k := by
  unfold omVal
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : - (Real.pi / 2) < ((k.val + 1 : ℕ) : ℝ) * Real.pi / 9 := by
    have hk : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have h2 : ((k.val + 1 : ℕ) : ℝ) * Real.pi / 9 < Real.pi / 2 := by
    have hk : ((k.val + 1 : ℕ) : ℝ) ≤ 4 := by
      have : k.val + 1 ≤ 4 := by omega
      exact_mod_cast this
    nlinarith
  have hcos : 0 < Real.cos (((k.val + 1 : ℕ) : ℝ) * Real.pi / 9) :=
    Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  linarith

private lemma omVal_rel : omVal 1 + omVal 3 = omVal 0 := by
  unfold omVal
  have h0 : (((((0 : Fin 4).val + 1 : ℕ) : ℝ) * Real.pi / 9)) = Real.pi / 9 := by norm_num
  have h1 : (((((1 : Fin 4).val + 1 : ℕ) : ℝ) * Real.pi / 9)) = Real.pi / 3 - Real.pi / 9 := by norm_num; ring
  have h3 : (((((3 : Fin 4).val + 1 : ℕ) : ℝ) * Real.pi / 9)) = Real.pi / 3 + Real.pi / 9 := by norm_num; ring
  rw [h0, h1, h3, Real.cos_sub, Real.cos_add, Real.cos_pi_div_three]
  ring

private lemma omVal_strictAnti : StrictAnti omVal := by
  intro a b hab
  unfold omVal
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha0 : (0 : ℝ) ≤ ((a.val + 1 : ℕ) : ℝ) * Real.pi / 9 := by positivity
  have hbpi : ((b.val + 1 : ℕ) : ℝ) * Real.pi / 9 ≤ Real.pi := by
    have : ((b.val + 1 : ℕ) : ℝ) ≤ 4 := by
      have : b.val + 1 ≤ 4 := by omega
      exact_mod_cast this
    nlinarith
  have hlt : ((a.val + 1 : ℕ) : ℝ) * Real.pi / 9 < ((b.val + 1 : ℕ) : ℝ) * Real.pi / 9 := by
    have : ((a.val + 1 : ℕ) : ℝ) < ((b.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_lt_add_right hab 1
    nlinarith
  have hc := Real.strictAntiOn_cos ⟨ha0, by linarith⟩ ⟨by linarith, hbpi⟩ hlt
  linarith

private noncomputable def pVec (k : Fin 4) (j : Fin 8) : ℝ :=
  if j.val % 2 = 0 then
    ((-1 : ℝ) ^ (j.val / 2)) * (2 / 3) * Real.sin (((j.val + 1 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) * Real.pi / 9)
  else 0

private noncomputable def qVec (k : Fin 4) (j : Fin 8) : ℝ :=
  if j.val % 2 = 1 then
    ((-1 : ℝ) ^ (j.val / 2)) * (2 / 3) * Real.sin (((j.val + 1 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) * Real.pi / 9)
  else 0

private def omegaR : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i j => if i.val + 1 = j.val then 1 else if j.val + 1 = i.val then -1 else 0

private lemma omegaR_mulVec_apply (u : Fin 8 → ℝ) (k : Fin 8) :
    Matrix.mulVec omegaR u k =
      (if h : k.val + 1 < 8 then u ⟨k.val + 1, h⟩ else 0) -
      (if h : 0 < k.val then u ⟨k.val - 1, by omega⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin 8, omegaR k j * u j =
      (if k.val + 1 = j.val then u j else 0) - (if j.val + 1 = k.val then u j else 0) := by
    intro j; unfold omegaR
    by_cases h1 : k.val + 1 = j.val
    · have h2 : ¬(j.val + 1 = k.val) := by omega
      simp [h1, h2]
    · by_cases h2 : j.val + 1 = k.val <;> simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  · by_cases h : k.val + 1 < 8
    · rw [dif_pos h, Finset.sum_eq_single ⟨k.val + 1, h⟩]
      · simp
      · intro j _ hj; rw [if_neg]; intro heq; exact hj (Fin.ext heq.symm)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dif_neg h]; apply Finset.sum_eq_zero; intro j _; rw [if_neg]; omega
  · by_cases h : 0 < k.val
    · rw [dif_pos h, Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
      · simp [show k.val - 1 + 1 = k.val by omega]
      · intro j _ hj; rw [if_neg]; intro heq; exact hj (Fin.ext (by dsimp; omega))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dif_neg h]; apply Finset.sum_eq_zero; intro j _; rw [if_neg]; omega

private lemma omegaR_transpose : omegaR.transpose = -omegaR := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, omegaR]
  by_cases h1 : j.val + 1 = i.val
  · have h2 : ¬(i.val + 1 = j.val) := by omega
    simp [h1, h2]
  · by_cases h2 : i.val + 1 = j.val <;> simp [h1, h2]

private lemma omegaR_pVec (k : Fin 4) : Matrix.mulVec omegaR (pVec k) = -(omVal k) • qVec k := by
  ext j
  rw [omegaR_mulVec_apply]
  set θ : ℝ := ((k.val + 1 : ℕ) : ℝ) * Real.pi / 9
  have hsin9 : Real.sin (9 * θ) = 0 := by
    have : 9 * θ = ((k.val + 1 : ℕ) : ℝ) * Real.pi := by dsimp [θ]; ring
    rw [this]; exact Real.sin_nat_mul_pi (k.val + 1)
  have hadd : ∀ m : ℝ, Real.sin ((m + 1) * θ) + Real.sin ((m - 1) * θ) = 2 * Real.cos θ * Real.sin (m * θ) := by
    intro m
    have h1 : (m + 1) * θ = m * θ + θ := by ring
    have h2 : (m - 1) * θ = m * θ - θ := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have hth : ∀ n : ℕ, ((n : ℝ) * ((k.val + 1 : ℕ) : ℝ) * Real.pi / 9) = (n : ℝ) * θ := by
    intro n; dsimp [θ]; ring
  have hth1 : ((k.val + 1 : ℕ) : ℝ) * Real.pi / 9 = θ := rfl
  fin_cases j <;> simp [pVec, qVec, omVal]
  · rw [show (3 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 3 * θ by dsimp [θ]; push_cast; ring,
        show ((k.val : ℝ) + 1) * Real.pi / 9 = θ by dsimp [θ]; push_cast; ring,
        show (2 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 2 * θ by dsimp [θ]; push_cast; ring]
    have := hadd 2; norm_num at this; linear_combination -(2 / 3 : ℝ) * this
  · rw [show (5 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 5 * θ by dsimp [θ]; push_cast; ring,
        show (3 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 3 * θ by dsimp [θ]; push_cast; ring,
        show ((k.val : ℝ) + 1) * Real.pi / 9 = θ by dsimp [θ]; push_cast; ring,
        show (4 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 4 * θ by dsimp [θ]; push_cast; ring]
    have := hadd 4; norm_num at this; linear_combination (2 / 3 : ℝ) * this
  · rw [show (7 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 7 * θ by dsimp [θ]; push_cast; ring,
        show (5 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 5 * θ by dsimp [θ]; push_cast; ring,
        show ((k.val : ℝ) + 1) * Real.pi / 9 = θ by dsimp [θ]; push_cast; ring,
        show (6 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 6 * θ by dsimp [θ]; push_cast; ring]
    have := hadd 6; norm_num at this; linear_combination -(2 / 3 : ℝ) * this
  · rw [show (7 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 7 * θ by dsimp [θ]; push_cast; ring,
        show ((k.val : ℝ) + 1) * Real.pi / 9 = θ by dsimp [θ]; push_cast; ring,
        show (8 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 8 * θ by dsimp [θ]; push_cast; ring]
    have := hadd 8; norm_num at this; linear_combination -(2 / 3 : ℝ) * this + (2 / 3 : ℝ) * hsin9

private lemma omegaR_qVec (k : Fin 4) : Matrix.mulVec omegaR (qVec k) = (omVal k) • pVec k := by
  ext j
  rw [omegaR_mulVec_apply]
  set θ : ℝ := ((k.val + 1 : ℕ) : ℝ) * Real.pi / 9
  have hadd : ∀ m : ℝ, Real.sin ((m + 1) * θ) + Real.sin ((m - 1) * θ) = 2 * Real.cos θ * Real.sin (m * θ) := by
    intro m
    have h1 : (m + 1) * θ = m * θ + θ := by ring
    have h2 : (m - 1) * θ = m * θ - θ := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  fin_cases j <;> simp [pVec, qVec, omVal]
  · rw [show (2 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 2 * θ by dsimp [θ]; push_cast; ring,
        show ((k.val : ℝ) + 1) * Real.pi / 9 = θ by dsimp [θ]; push_cast; ring]
    have := hadd 1; norm_num at this; linear_combination (2 / 3 : ℝ) * this
  · rw [show (4 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 4 * θ by dsimp [θ]; push_cast; ring,
        show (2 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 2 * θ by dsimp [θ]; push_cast; ring,
        show ((k.val : ℝ) + 1) * Real.pi / 9 = θ by dsimp [θ]; push_cast; ring,
        show (3 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 3 * θ by dsimp [θ]; push_cast; ring]
    have := hadd 3; norm_num at this; linear_combination -(2 / 3 : ℝ) * this
  · rw [show (6 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 6 * θ by dsimp [θ]; push_cast; ring,
        show (4 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 4 * θ by dsimp [θ]; push_cast; ring,
        show ((k.val : ℝ) + 1) * Real.pi / 9 = θ by dsimp [θ]; push_cast; ring,
        show (5 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 5 * θ by dsimp [θ]; push_cast; ring]
    have := hadd 5; norm_num at this; linear_combination (2 / 3 : ℝ) * this
  · rw [show (8 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 8 * θ by dsimp [θ]; push_cast; ring,
        show (6 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 6 * θ by dsimp [θ]; push_cast; ring,
        show ((k.val : ℝ) + 1) * Real.pi / 9 = θ by dsimp [θ]; push_cast; ring,
        show (7 : ℝ) * ((k.val : ℝ) + 1) * Real.pi / 9 = 7 * θ by dsimp [θ]; push_cast; ring]
    have := hadd 7; norm_num at this; linear_combination -(2 / 3 : ℝ) * this

private lemma pVec_dot_self (k : Fin 4) : dotProduct (pVec k) (pVec k) = 1 := by
  simp only [dotProduct, Fin.sum_univ_eight]
  set θ : ℝ := ((k.val + 1 : ℕ) : ℝ) * Real.pi / 9
  have hp0 : pVec k 0 = (2 / 3) * Real.sin θ := by simp [pVec, θ]
  have hp1 : pVec k 1 = 0 := by simp [pVec]
  have hp2 : pVec k 2 = -(2 / 3) * Real.sin (3 * θ) := by
    simp [pVec]; congr 1; dsimp [θ]; push_cast; ring
  have hp3 : pVec k 3 = 0 := by simp [pVec]
  have hp4 : pVec k 4 = (2 / 3) * Real.sin (5 * θ) := by
    simp [pVec]; congr 1; dsimp [θ]; push_cast; ring
  have hp5 : pVec k 5 = 0 := by simp [pVec]
  have hp6 : pVec k 6 = -(2 / 3) * Real.sin (7 * θ) := by
    simp [pVec]; congr 1; dsimp [θ]; push_cast; ring
  have hp7 : pVec k 7 = 0 := by simp [pVec]
  rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
  -- Telescoping sum: 2 sin(2θ) (cos(2θ) + cos(6θ) + cos(10θ) + cos(14θ)) = sin(16θ) = -sin(2θ)
  have hsin2_ne : Real.sin (2 * θ) ≠ 0 := by
    apply ne_of_gt
    apply Real.sin_pos_of_pos_of_lt_pi
    · have hk : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by positivity
      dsimp [θ]; nlinarith [Real.pi_pos]
    · have hk : ((k.val + 1 : ℕ) : ℝ) ≤ 4 := by
        have : k.val + 1 ≤ 4 := by omega
        exact_mod_cast this
      dsimp [θ]; nlinarith [Real.pi_pos]
  have hsin16 : Real.sin (16 * θ) = -Real.sin (2 * θ) := by
    have h18 : 16 * θ = ((2 * (k.val + 1) : ℕ) : ℝ) * Real.pi - 2 * θ := by
      dsimp [θ]; push_cast; ring
    rw [h18, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    have hev : (-1 : ℝ) ^ (2 * (k.val + 1)) = 1 := by rw [pow_mul]; norm_num
    rw [hev]; ring
  have hprod : ∀ a : ℝ, 2 * Real.sin (2 * θ) * Real.cos (a * θ) =
      Real.sin ((a + 2) * θ) - Real.sin ((a - 2) * θ) := by
    intro a
    have h1 : (a + 2) * θ = a * θ + 2 * θ := by ring
    have h2 : (a - 2) * θ = a * θ - 2 * θ := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have hcos_sum : Real.cos (2 * θ) + Real.cos (6 * θ) + Real.cos (10 * θ) + Real.cos (14 * θ) = -(1 / 2) := by
    have hmul : 2 * Real.sin (2 * θ) * (Real.cos (2 * θ) + Real.cos (6 * θ) + Real.cos (10 * θ) + Real.cos (14 * θ)) =
        -Real.sin (2 * θ) := by
      have p1 := hprod 2; have p2 := hprod 6; have p3 := hprod 10; have p4 := hprod 14
      norm_num at p1 p2 p3 p4
      linear_combination p1 + p2 + p3 + p4 + hsin16
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hsin2_ne)
    linarith
  have hsq : ∀ x : ℝ, Real.sin x * Real.sin x = (1 - Real.cos (2 * x)) / 2 := by
    intro x
    have h := Real.cos_two_mul x
    have h2 := Real.sin_sq_add_cos_sq x
    nlinarith
  have s1 := hsq θ; have s3 := hsq (3 * θ); have s5 := hsq (5 * θ); have s7 := hsq (7 * θ)
  have e3 : 2 * (3 * θ) = 6 * θ := by ring
  have e5 : 2 * (5 * θ) = 10 * θ := by ring
  have e7 : 2 * (7 * θ) = 14 * θ := by ring
  rw [e3] at s3; rw [e5] at s5; rw [e7] at s7
  linear_combination (4 / 9 : ℝ) * (s1 + s3 + s5 + s7) - (2 / 9 : ℝ) * hcos_sum

private lemma dot_omegaR_left (u v : Fin 8 → ℝ) :
    dotProduct (Matrix.mulVec omegaR u) v = -dotProduct u (Matrix.mulVec omegaR v) := by
  calc dotProduct (Matrix.mulVec omegaR u) v
      = dotProduct (Matrix.vecMul u omegaR.transpose) v := by rw [Matrix.vecMul_transpose]
    _ = dotProduct u (Matrix.mulVec omegaR.transpose v) := by rw [Matrix.dotProduct_mulVec]
    _ = -dotProduct u (Matrix.mulVec omegaR v) := by rw [omegaR_transpose, Matrix.neg_mulVec, dotProduct_neg]

private lemma qVec_dot_self (k : Fin 4) : dotProduct (qVec k) (qVec k) = 1 := by
  have hw := ne_of_gt (omVal_pos k)
  have h1 : dotProduct (Matrix.mulVec omegaR (pVec k)) (qVec k) =
      -dotProduct (pVec k) (Matrix.mulVec omegaR (qVec k)) := dot_omegaR_left _ _
  rw [omegaR_pVec, omegaR_qVec, smul_dotProduct, dotProduct_smul, pVec_dot_self] at h1
  simp only [smul_eq_mul, neg_mul, mul_one, neg_inj] at h1
  exact mul_left_cancel₀ hw (by linarith)

private lemma pVec_dot_qVec (a b : Fin 4) : dotProduct (pVec a) (qVec b) = 0 := by
  simp only [dotProduct]
  apply Finset.sum_eq_zero; intro j _
  unfold pVec qVec
  by_cases h : j.val % 2 = 0
  · have h1 : j.val % 2 ≠ 1 := by omega
    simp [h, h1]
  · simp [h]

private lemma pVec_dot_ne {a b : Fin 4} (hab : a ≠ b) : dotProduct (pVec a) (pVec b) = 0 := by
  have hsym : ∀ u v : Fin 8 → ℝ,
      dotProduct (Matrix.mulVec omegaR (Matrix.mulVec omegaR u)) v =
      dotProduct u (Matrix.mulVec omegaR (Matrix.mulVec omegaR v)) := by
    intro u v
    rw [dot_omegaR_left, dot_omegaR_left, neg_neg]
  have h := hsym (pVec a) (pVec b)
  rw [omegaR_pVec, Matrix.mulVec_smul, omegaR_qVec, omegaR_pVec, Matrix.mulVec_smul, omegaR_qVec] at h
  simp only [smul_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, neg_mul] at h
  have hne : omVal a * omVal a ≠ omVal b * omVal b := by
    intro heq
    have ha := omVal_pos a; have hb := omVal_pos b
    have hval : omVal a = omVal b := by nlinarith
    exact hab (omVal_strictAnti.injective hval)
  by_contra hdot
  apply hne
  exact mul_right_cancel₀ hdot (by linarith)

private lemma qVec_dot_ne {a b : Fin 4} (hab : a ≠ b) : dotProduct (qVec a) (qVec b) = 0 := by
  have hsym : ∀ u v : Fin 8 → ℝ,
      dotProduct (Matrix.mulVec omegaR (Matrix.mulVec omegaR u)) v =
      dotProduct u (Matrix.mulVec omegaR (Matrix.mulVec omegaR v)) := by
    intro u v
    rw [dot_omegaR_left, dot_omegaR_left, neg_neg]
  have h := hsym (qVec a) (qVec b)
  rw [omegaR_qVec, Matrix.mulVec_smul, omegaR_pVec, omegaR_qVec, Matrix.mulVec_smul, omegaR_pVec] at h
  simp only [smul_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_neg] at h
  have hne : omVal a * omVal a ≠ omVal b * omVal b := by
    intro heq
    have ha := omVal_pos a; have hb := omVal_pos b
    have hval : omVal a = omVal b := by nlinarith
    exact hab (omVal_strictAnti.injective hval)
  by_contra hdot
  apply hne
  exact mul_right_cancel₀ hdot (by linarith)

private lemma pq_completeness :
    ∑ k : Fin 4, (Matrix.of (fun i j => pVec k i * pVec k j + qVec k i * qVec k j) : Matrix (Fin 8) (Fin 8) ℝ) = 1 := by
  -- Put pVec 0..3 and qVec 0..3 as columns of an 8x8 matrix P; show Pᵀ * P = 1 => P * Pᵀ = 1!
  let P : Matrix (Fin 8) (Fin 8) ℝ := fun i c =>
    if h : c.val < 4 then pVec ⟨c.val, h⟩ i else qVec ⟨c.val - 4, by omega⟩ i
  have hPtP : P.transpose * P = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    change dotProduct (fun i => P i a) (fun i => P i b) = if a = b then 1 else 0
    by_cases ha : a.val < 4 <;> by_cases hb : b.val < 4
    · have hPa : (fun i => P i a) = pVec ⟨a.val, ha⟩ := by ext i; simp [P, ha]
      have hPb : (fun i => P i b) = pVec ⟨b.val, hb⟩ := by ext i; simp [P, hb]
      rw [hPa, hPb]
      by_cases hab : a = b
      · subst hab; simp [pVec_dot_self]
      · rw [if_neg hab]
        exact pVec_dot_ne (fun h => hab (Fin.ext (by have := congr_arg Fin.val h; exact this)))
    · have hPa : (fun i => P i a) = pVec ⟨a.val, ha⟩ := by ext i; simp [P, ha]
      have hPb : (fun i => P i b) = qVec ⟨b.val - 4, by omega⟩ := by ext i; simp [P, hb]
      rw [hPa, hPb, if_neg (by intro h; subst h; omega)]
      exact pVec_dot_qVec _ _
    · have hPa : (fun i => P i a) = qVec ⟨a.val - 4, by omega⟩ := by ext i; simp [P, ha]
      have hPb : (fun i => P i b) = pVec ⟨b.val, hb⟩ := by ext i; simp [P, hb]
      rw [hPa, hPb, if_neg (by intro h; subst h; omega), dotProduct_comm]
      exact pVec_dot_qVec _ _
    · have hPa : (fun i => P i a) = qVec ⟨a.val - 4, by omega⟩ := by ext i; simp [P, ha]
      have hPb : (fun i => P i b) = qVec ⟨b.val - 4, by omega⟩ := by ext i; simp [P, hb]
      rw [hPa, hPb]
      by_cases hab : a = b
      · subst hab; simp [qVec_dot_self]
      · rw [if_neg hab]
        exact qVec_dot_ne (fun h => hab (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)))
  have hdet : IsUnit P.det := by
    have hmul : P.transpose.det * P.det = 1 := by rw [← Matrix.det_mul, hPtP, Matrix.det_one]
    exact isUnit_iff_exists_inv'.mpr ⟨P.transpose.det, hmul⟩
  have hinv : P⁻¹ = P.transpose := Matrix.inv_eq_left_inv hPtP
  have hPPt : P * P.transpose = 1 := by rw [← hinv]; exact Matrix.mul_nonsing_inv P hdet
  rw [← hPPt]
  ext i j
  simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four, Fin.sum_univ_eight]
  have hP0 : ∀ x, P x 0 = pVec 0 x := fun x => by simp [P]
  have hP1 : ∀ x, P x 1 = pVec 1 x := fun x => by simp [P]
  have hP2 : ∀ x, P x 2 = pVec 2 x := fun x => by simp [P]
  have hP3 : ∀ x, P x 3 = pVec 3 x := fun x => by simp [P]
  have hP4 : ∀ x, P x 4 = qVec 0 x := fun x => by simp [P]
  have hP5 : ∀ x, P x 5 = qVec 1 x := fun x => by simp [P]
  have hP6 : ∀ x, P x 6 = qVec 2 x := fun x => by simp [P]
  have hP7 : ∀ x, P x 7 = qVec 3 x := fun x => by simp [P]
  rw [hP0, hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP0, hP1, hP2, hP3, hP4, hP5, hP6, hP7]
  ring

private noncomputable def uVec (k : Fin 4) (j : Fin 8) : ℂ :=
  ((pVec k j / Real.sqrt (omVal k) : ℝ) : ℂ)

private noncomputable def vVec (k : Fin 4) (j : Fin 8) : ℂ :=
  ((qVec k j / Real.sqrt (omVal k) : ℝ) : ℂ)

private noncomputable def BMat (k : Fin 4) : Matrix (Fin 8) (Fin 8) ℂ :=
  rank2 (uVec k) (vVec k)

private lemma omegaM_mulVec_ofReal (w : Fin 8 → ℝ) :
    Matrix.mulVec omegaM (fun j => (w j : ℂ)) = fun j => ((Matrix.mulVec omegaR w j : ℝ) : ℂ) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl; intro i _
  congr 1; unfold omegaM omegaR; split_ifs <;> simp

private lemma uVec_dot_omega_vVec (k : Fin 4) :
    dotProduct (uVec k) (Matrix.mulVec omegaM (vVec k)) = 1 := by
  have hw := omVal_pos k
  have hsq : Real.sqrt (omVal k) * Real.sqrt (omVal k) = omVal k := Real.mul_self_sqrt (le_of_lt hw)
  have hv : vVec k = fun j => (((Real.sqrt (omVal k))⁻¹ * qVec k j : ℝ) : ℂ) := by
    ext j; simp [vVec, div_eq_inv_mul]
  have hu : uVec k = fun j => (((Real.sqrt (omVal k))⁻¹ * pVec k j : ℝ) : ℂ) := by
    ext j; simp [uVec, div_eq_inv_mul]
  rw [hu, hv, omegaM_mulVec_ofReal]
  have hmv : Matrix.mulVec omegaR (fun j => (Real.sqrt (omVal k))⁻¹ * qVec k j) =
      ((Real.sqrt (omVal k))⁻¹ * omVal k) • pVec k := by
    change Matrix.mulVec omegaR ((Real.sqrt (omVal k))⁻¹ • qVec k) = _
    rw [Matrix.mulVec_smul, omegaR_qVec, smul_smul]
  rw [hmv]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  norm_cast
  have hsum : (∑ x : Fin 8, (Real.sqrt (omVal k))⁻¹ * pVec k x * ((Real.sqrt (omVal k))⁻¹ * omVal k * pVec k x)) =
      ((Real.sqrt (omVal k))⁻¹ * (Real.sqrt (omVal k))⁻¹ * omVal k) * dotProduct (pVec k) (pVec k) := by
    simp only [dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  rw [hsum, pVec_dot_self, mul_one]
  have hsqrt_ne : Real.sqrt (omVal k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hw)
  field_simp [hsqrt_ne]
  rw [sq]; exact hsq.symm

private lemma sum_omVal_BMat : ∑ k : Fin 4, ((omVal k : ℝ) : ℂ) • BMat k = 1 := by
  ext i j
  have h := congr_fun (congr_fun pq_completeness i) j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, BMat, rank2, Matrix.of_apply,
    uVec, vVec, Matrix.one_apply]
  have hterm : ∀ k : Fin 4,
      ((omVal k : ℝ) : ℂ) * (((pVec k i / Real.sqrt (omVal k) : ℝ) : ℂ) * ((pVec k j / Real.sqrt (omVal k) : ℝ) : ℂ) +
        ((qVec k i / Real.sqrt (omVal k) : ℝ) : ℂ) * ((qVec k j / Real.sqrt (omVal k) : ℝ) : ℂ)) =
      (((pVec k i * pVec k j + qVec k i * qVec k j : ℝ)) : ℂ) := by
    intro k
    have hsq : Real.sqrt (omVal k) * Real.sqrt (omVal k) = omVal k :=
      Real.mul_self_sqrt (le_of_lt (omVal_pos k))
    have hne : Real.sqrt (omVal k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (omVal_pos k))
    norm_cast
    field_simp [hne]
    rw [show Real.sqrt (omVal k) ^ 2 = omVal k by rw [sq]; exact hsq]
  simp_rw [hterm, ← Complex.ofReal_sum]
  simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply] at h
  rw [h]
  split_ifs <;> simp

private lemma brM_BMat_zero {a b : Fin 4} (hab : a ≠ b) : brM (BMat a) (BMat b) = 0 := by
  have hmul : BMat a * omegaM * BMat b = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply, BMat, rank2, Matrix.of_apply]
    -- Show ∑ r, BMat a i r * (omegaM *ᵥ (col j of BMat b)) r = 0
    have hcol : ∀ r : Fin 8,
        (∑ s : Fin 8, omegaM r s * (uVec b s * uVec b j + vVec b s * vVec b j)) =
          uVec b j * Matrix.mulVec omegaM (uVec b) r + vVec b j * Matrix.mulVec omegaM (vVec b) r := by
      intro r
      simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> (apply Finset.sum_congr rfl; intro s _; ring)
    -- Rewrite (BMat a * omegaM * BMat b) i j using associativity
    have hassoc : (∑ s : Fin 8, (∑ r : Fin 8, (uVec a i * uVec a r + vVec a i * vVec a r) * omegaM r s) *
          (uVec b s * uVec b j + vVec b s * vVec b j)) =
        ∑ r : Fin 8, (uVec a i * uVec a r + vVec a i * vVec a r) *
          (∑ s : Fin 8, omegaM r s * (uVec b s * uVec b j + vVec b s * vVec b j)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hassoc]
    simp_rw [hcol]
    -- Check dot products of uVec a, vVec a with omegaM *ᵥ uVec b, omegaM *ᵥ vVec b are all 0!
    have hu_om : Matrix.mulVec omegaM (uVec b) = (-(omVal b : ℂ)) • vVec b := by
      have hu : uVec b = fun r => (((Real.sqrt (omVal b))⁻¹ * pVec b r : ℝ) : ℂ) := by
        ext r; simp [uVec, div_eq_inv_mul]
      rw [hu, omegaM_mulVec_ofReal]
      have hmv : Matrix.mulVec omegaR ((Real.sqrt (omVal b))⁻¹ • pVec b) =
          (-(omVal b) * (Real.sqrt (omVal b))⁻¹) • qVec b := by
        rw [Matrix.mulVec_smul, omegaR_pVec, smul_smul]; ring_nf
      change (fun j => ((Matrix.mulVec omegaR ((Real.sqrt (omVal b))⁻¹ • pVec b) j : ℝ) : ℂ)) = _
      rw [hmv]; ext r; simp [vVec, div_eq_inv_mul]; ring
    have hv_om : Matrix.mulVec omegaM (vVec b) = (omVal b : ℂ) • uVec b := by
      have hv : vVec b = fun r => (((Real.sqrt (omVal b))⁻¹ * qVec b r : ℝ) : ℂ) := by
        ext r; simp [vVec, div_eq_inv_mul]
      rw [hv, omegaM_mulVec_ofReal]
      have hmv : Matrix.mulVec omegaR ((Real.sqrt (omVal b))⁻¹ • qVec b) =
          ((omVal b) * (Real.sqrt (omVal b))⁻¹) • pVec b := by
        rw [Matrix.mulVec_smul, omegaR_qVec, smul_smul]; ring_nf
      change (fun j => ((Matrix.mulVec omegaR ((Real.sqrt (omVal b))⁻¹ • qVec b) j : ℝ) : ℂ)) = _
      rw [hmv]; ext r; simp [uVec, div_eq_inv_mul]; ring
    rw [hu_om, hv_om]
    have hd_uu : dotProduct (uVec a) (uVec b) = 0 := by
      simp only [dotProduct, uVec, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      norm_cast
      have h1 : (∑ x : Fin 8, pVec a x / Real.sqrt (omVal a) * (pVec b x / Real.sqrt (omVal b))) =
          (Real.sqrt (omVal a) * Real.sqrt (omVal b))⁻¹ * dotProduct (pVec a) (pVec b) := by
        simp only [dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      rw [h1, pVec_dot_ne hab, mul_zero]
    have hd_vv : dotProduct (vVec a) (vVec b) = 0 := by
      simp only [dotProduct, vVec, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      norm_cast
      have h1 : (∑ x : Fin 8, qVec a x / Real.sqrt (omVal a) * (qVec b x / Real.sqrt (omVal b))) =
          (Real.sqrt (omVal a) * Real.sqrt (omVal b))⁻¹ * dotProduct (qVec a) (qVec b) := by
        simp only [dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      rw [h1, qVec_dot_ne hab, mul_zero]
    have hd_uv : dotProduct (uVec a) (vVec b) = 0 := by
      simp only [dotProduct, uVec, vVec, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      norm_cast
      have h1 : (∑ x : Fin 8, pVec a x / Real.sqrt (omVal a) * (qVec b x / Real.sqrt (omVal b))) =
          (Real.sqrt (omVal a) * Real.sqrt (omVal b))⁻¹ * dotProduct (pVec a) (qVec b) := by
        simp only [dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      rw [h1, pVec_dot_qVec, mul_zero]
    have hd_vu : dotProduct (vVec a) (uVec b) = 0 := by
      simp only [dotProduct, uVec, vVec, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      norm_cast
      have h1 : (∑ x : Fin 8, qVec a x / Real.sqrt (omVal a) * (pVec b x / Real.sqrt (omVal b))) =
          (Real.sqrt (omVal a) * Real.sqrt (omVal b))⁻¹ * dotProduct (pVec b) (qVec a) := by
        simp only [dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      rw [h1, pVec_dot_qVec, mul_zero]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hexp : (∑ r : Fin 8, (uVec a i * uVec a r + vVec a i * vVec a r) *
          (uVec b j * (-(omVal b : ℂ) * vVec b r) + vVec b j * ((omVal b : ℂ) * uVec b r))) =
        uVec a i * uVec b j * (-(omVal b : ℂ)) * dotProduct (uVec a) (vVec b) +
        uVec a i * vVec b j * (omVal b : ℂ) * dotProduct (uVec a) (uVec b) +
        vVec a i * uVec b j * (-(omVal b : ℂ)) * dotProduct (vVec a) (vVec b) +
        vVec a i * vVec b j * (omVal b : ℂ) * dotProduct (vVec a) (uVec b) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [hexp, hd_uv, hd_uu, hd_vv, hd_vu]; ring
  have hmul2 : BMat b * omegaM * BMat a = 0 := by
    have hT : (BMat a * omegaM * BMat b).transpose = 0 := by rw [hmul, Matrix.transpose_zero]
    have hBa : (BMat a).transpose = BMat a := rank2_transpose _ _
    have hBb : (BMat b).transpose = BMat b := rank2_transpose _ _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, omegaM_transpose,
        hBa, hBb, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc] at hT
    exact neg_eq_zero.mp hT
  unfold brM; rw [hmul, hmul2, sub_self]

private lemma good_BMat {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) (k : Fin 4) :
    Good g (BMat k) := by
  have hsin7 : Real.sin (7 * ((k.val + 1 : ℕ) : ℝ) * Real.pi / 9) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hmul : (m : ℝ) * 9 = (7 * (k.val + 1) : ℕ) := by
      have : ((m : ℝ) * 9) * Real.pi = ((7 * (k.val + 1) : ℕ) : ℝ) * Real.pi := by
        have hm' : (m : ℝ) * Real.pi * 9 = 7 * ((k.val + 1 : ℕ) : ℝ) * Real.pi := by linarith
        push_cast at hm' ⊢; linear_combination hm'
      exact mul_right_cancel₀ hpi this
    have hint : m * 9 = ((7 * (k.val + 1) : ℕ) : ℤ) := by exact_mod_cast hmul
    fin_cases k <;> omega
  have hsqrt_ne : Real.sqrt (omVal k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (omVal_pos k))
  have hp6_ne : pVec k 6 ≠ 0 := by
    have hp6 : pVec k 6 = (-1 : ℝ) ^ 3 * (2 / 3) * Real.sin (7 * ((k.val + 1 : ℕ) : ℝ) * Real.pi / 9) := by
      simp [pVec]
    rw [hp6]
    exact mul_ne_zero (by norm_num) hsin7
  have hu6 : uVec k 6 ≠ 0 := by
    unfold uVec; norm_cast; exact div_ne_zero hp6_ne hsqrt_ne
  have hv75 : vVec k 7 ≠ vVec k 5 := by
    intro heq
    have hmv := congr_fun (omegaR_qVec k) 6
    rw [omegaR_mulVec_apply] at hmv
    have hmv' : qVec k 7 - qVec k 5 = omVal k * pVec k 6 := by simpa using hmv
    have hq75 : qVec k 7 = qVec k 5 := by
      unfold vVec at heq
      have hreal : qVec k 7 / Real.sqrt (omVal k) = qVec k 5 / Real.sqrt (omVal k) := by exact_mod_cast heq
      exact (div_left_inj' hsqrt_ne).mp hreal
    rw [hq75, sub_self] at hmv'
    exact mul_ne_zero (ne_of_gt (omVal_pos k)) hp6_ne hmv'.symm
  apply good_of_even_odd_pair g (uVec k) (vVec k)
  · simp [uVec, pVec]
  · simp [uVec, pVec]
  · exact hu6
  · simp [vVec, qVec]
  · simp [vVec, qVec]
  · exact hv75
  · exact uVec_dot_omega_vVec k

-- Part 5: Commuting elements H_k with H_k^3 = w_k^2 H_k, idempotents, and degree < 81!

private def sgn3 (s : Fin 3) : ℂ :=
  if s = 0 then -1 else if s = 1 then 0 else 1

private noncomputable def idem3 {R : Type*} [Ring R] [Algebra ℂ R] (H : R) (w : ℂ) (s : Fin 3) : R :=
  if s = 0 then (1 / (2 * w ^ 2)) • (H * H - w • H)
  else if s = 1 then 1 - (1 / w ^ 2) • (H * H)
  else (1 / (2 * w ^ 2)) • (H * H + w • H)

private lemma sum_idem3 {R : Type*} [Ring R] [Algebra ℂ R] (H : R) (w : ℂ) (hw : w ≠ 0) :
    ∑ s : Fin 3, idem3 H w s = 1 := by
  rw [Fin.sum_univ_three]
  unfold idem3
  simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.one_ne_ofNat, Fin.reduceEq]
  have h1 : (1 / (2 * w ^ 2)) • (H * H - w • H) + (1 / (2 * w ^ 2)) • (H * H + w • H) =
      (1 / w ^ 2) • (H * H) := by
    rw [smul_sub, smul_add]
    have hadd : (1 / (2 * w ^ 2)) • (H * H) + (1 / (2 * w ^ 2)) • (H * H) = (1 / w ^ 2) • (H * H) := by
      rw [← add_smul]; congr 1; field_simp [hw]; ring
    calc (1 / (2 * w ^ 2)) • (H * H) - (1 / (2 * w ^ 2)) • (w • H) +
          ((1 / (2 * w ^ 2)) • (H * H) + (1 / (2 * w ^ 2)) • (w • H))
        = (1 / (2 * w ^ 2)) • (H * H) + (1 / (2 * w ^ 2)) • (H * H) := by abel
      _ = (1 / w ^ 2) • (H * H) := hadd
  calc (1 / (2 * w ^ 2)) • (H * H - w • H) + (1 - (1 / w ^ 2) • (H * H)) +
        (1 / (2 * w ^ 2)) • (H * H + w • H)
      = ((1 / (2 * w ^ 2)) • (H * H - w • H) + (1 / (2 * w ^ 2)) • (H * H + w • H)) +
          (1 - (1 / w ^ 2) • (H * H)) := by abel
    _ = (1 / w ^ 2) • (H * H) + (1 - (1 / w ^ 2) • (H * H)) := by rw [h1]
    _ = 1 := by abel

private lemma mul_idem3 {R : Type*} [Ring R] [Algebra ℂ R] (H : R) (w : ℂ) (hw : w ≠ 0)
    (hH : H * H * H = (w ^ 2) • H) (s : Fin 3) :
    H * idem3 H w s = (sgn3 s * w) • idem3 H w s := by
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  fin_cases s
  · change H * ((1 / (2 * w ^ 2)) • (H * H - w • H)) = (-1 * w) • ((1 / (2 * w ^ 2)) • (H * H - w • H))
    rw [mul_smul_comm, mul_sub, mul_smul_comm, ← mul_assoc, hH]
    simp only [smul_sub, smul_smul]
    have c1 : 1 / (2 * w ^ 2) * w ^ 2 = -(-1 * w * (1 / (2 * w ^ 2) * w)) := by field_simp [hw]
    have c2 : -(1 / (2 * w ^ 2) * w) = -1 * w * (1 / (2 * w ^ 2)) := by field_simp [hw]
    rw [c1, ← c2, neg_smul, neg_smul]; abel
  · change H * (1 - (1 / w ^ 2) • (H * H)) = (0 * w) • (1 - (1 / w ^ 2) • (H * H))
    rw [mul_sub, mul_one, mul_smul_comm, ← mul_assoc, hH, smul_smul,
        show 1 / w ^ 2 * w ^ 2 = 1 by field_simp [hw], one_smul, sub_self, zero_mul, zero_smul]
  · change H * ((1 / (2 * w ^ 2)) • (H * H + w • H)) = (1 * w) • ((1 / (2 * w ^ 2)) • (H * H + w • H))
    rw [mul_smul_comm, mul_add, mul_smul_comm, ← mul_assoc, hH]
    simp only [smul_add, smul_smul]
    have c1 : 1 / (2 * w ^ 2) * w ^ 2 = 1 * w * (1 / (2 * w ^ 2) * w) := by field_simp [hw]
    have c2 : 1 / (2 * w ^ 2) * w = 1 * w * (1 / (2 * w ^ 2)) := by field_simp [hw]
    rw [c1, c2, add_comm]

private lemma aeval_prod_linear_eq_zero {R : Type*} [Ring R] [Algebra ℂ R] (g : TL9Gen R) :
    ∃ P : Polynomial ℂ, P.Monic ∧ P.natDegree < 81 ∧ Polynomial.aeval (-(∑ i : Fin 8, g.e i)) P = 0 := by
  let w : Fin 4 → ℂ := fun k => (omVal k : ℂ)
  let H : Fin 4 → R := fun k => (-Complex.I * w k) • phi g (BMat k)
  have hsumH : H 0 + H 1 + H 2 + H 3 = -(∑ i : Fin 8, g.e i) := by
    have h1 : ∑ k : Fin 4, H k = (-Complex.I) • phi g (∑ k : Fin 4, w k • BMat k) := by
      rw [phi_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [phi_smul, smul_smul]
    rw [Fin.sum_univ_four] at h1
    rw [h1, sum_omVal_BMat, phi_one, Finset.smul_sum]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    simp only [xGen, smul_smul]
    have hI : (-Complex.I) * (-Complex.I) = -1 := by
      have := Complex.I_mul_I; linear_combination this
    rw [hI, neg_smul, one_smul]
  have hcommH : ∀ a b : Fin 4, H a * H b = H b * H a := by
    intro a b
    by_cases hab : a = b
    · subst hab; rfl
    · have hbr := phi_brM g (BMat a) (BMat b) (rank2_transpose _ _) (rank2_transpose _ _)
      rw [brM_BMat_zero hab, phi_zero] at hbr
      simp only [commR, sub_eq_zero] at hbr
      simp only [H, smul_mul_assoc, mul_smul_comm, smul_smul, hbr, mul_comm]
  have hcubeH : ∀ k : Fin 4, H k * H k * H k = (w k ^ 2) • H k := by
    intro k
    have hgood := (good_BMat g k).2
    simp only [H, smul_mul_assoc, mul_smul_comm, smul_smul, hgood, smul_neg]
    have hI : (-Complex.I * w k) * ((-Complex.I * w k) * (-Complex.I * w k)) =
        -(w k ^ 2 * (-Complex.I * w k)) := by
      have := Complex.I_mul_I
      linear_combination -(Complex.I * w k ^ 3) * this
    rw [hI, neg_smul, neg_neg]
  have hw_ne : ∀ k : Fin 4, w k ≠ 0 := fun k => by
    dsimp only [w]; exact_mod_cast ne_of_gt (omVal_pos k)
  let evalC : Fin 3 × Fin 3 × Fin 3 × Fin 3 → ℂ :=
    fun c => sgn3 c.1 * w 0 + sgn3 c.2.1 * w 1 + sgn3 c.2.2.1 * w 2 + sgn3 c.2.2.2 * w 3
  let S : Finset ℂ := Finset.univ.image evalC
  have hS_lt : S.card < 81 := by
    let c1 : Fin 3 × Fin 3 × Fin 3 × Fin 3 := (2, 1, 1, 1)
    let c2 : Fin 3 × Fin 3 × Fin 3 × Fin 3 := (1, 2, 1, 2)
    have hne : c1 ≠ c2 := by decide
    have heq : evalC c1 = evalC c2 := by
      simp only [evalC, c1, c2, sgn3, Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, add_zero, zero_add]
      have hrel : (omVal 1 : ℂ) + (omVal 3 : ℂ) = (omVal 0 : ℂ) := by exact_mod_cast omVal_rel
      simpa [w] using hrel.symm
    have hsub : S = (Finset.univ.erase c1).image evalC := by
      ext x; simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨c, rfl⟩
        by_cases hc : c = c1
        · exact ⟨c2, ⟨hne.symm, trivial⟩, by rw [hc, heq]⟩
        · exact ⟨c, ⟨hc, trivial⟩, rfl⟩
      · rintro ⟨c, _, rfl⟩; exact ⟨c, rfl⟩
    calc S.card = ((Finset.univ.erase c1).image evalC).card := by rw [hsub]
      _ ≤ (Finset.univ.erase c1).card := Finset.card_image_le
      _ < (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3 × Fin 3)).card :=
          Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_univ c1))
      _ = 81 := by decide
  let P : Polynomial ℂ := ∏ lam ∈ S, (Polynomial.X - Polynomial.C lam)
  refine ⟨P, ?_, ?_, ?_⟩
  · exact Polynomial.monic_prod_of_monic _ _ (fun lam _ => Polynomial.monic_X_sub_C lam)
  · rw [Polynomial.natDegree_prod_of_monic _ _ (fun lam _ => Polynomial.monic_X_sub_C lam)]
    simp [Polynomial.natDegree_X_sub_C, hS_lt]
  · -- Show aeval (H 0 + H 1 + H 2 + H 3) P = 0 by multiplying by 1 = ∑ c, P_0(c.1) P_1(c.2.1) P_2(c.2.2.1) P_3(c.2.2.2)
    rw [← hsumH]
    set h := H 0 + H 1 + H 2 + H 3
    have h_aeval_lin : ∀ lam : ℂ, Polynomial.aeval h (Polynomial.X - Polynomial.C lam) = h - algebraMap ℂ R lam := by
      intro lam; simp
    let Q : Fin 4 → Fin 3 → R := fun k s => idem3 (H k) (w k) s
    have hQ_comm_H : ∀ a b s, H a * Q b s = Q b s * H a := by
      intro a b s
      simp only [Q, idem3]
      split_ifs <;> simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, add_mul,
        mul_one, one_mul, ← mul_assoc, hcommH a b] <;>
        (try rw [mul_assoc (H b) (H a) (H b), hcommH a b, ← mul_assoc])
    have hQ_comm_h : ∀ b s, h * Q b s = Q b s * h := by
      intro b s
      simp only [h, add_mul, mul_add, hQ_comm_H]
    have h_ann : ∀ c : Fin 3 × Fin 3 × Fin 3 × Fin 3,
        (h - algebraMap ℂ R (evalC c)) * (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2) = 0 := by
      intro c
      have h0 : H 0 * (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2) =
          (sgn3 c.1 * w 0) • (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2) := by
        simp only [← mul_assoc]; rw [mul_idem3 (H 0) (w 0) (hw_ne 0) (hcubeH 0) c.1, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
      have h1 : H 1 * (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2) =
          (sgn3 c.2.1 * w 1) • (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2) := by
        calc H 1 * (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2)
            = (H 1 * Q 0 c.1) * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2 := by simp only [mul_assoc]
          _ = Q 0 c.1 * (H 1 * Q 1 c.2.1) * Q 2 c.2.2.1 * Q 3 c.2.2.2 := by rw [hQ_comm_H]; simp only [mul_assoc]
          _ = (sgn3 c.2.1 * w 1) • (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2) := by
              change Q 0 c.1 * (H 1 * idem3 (H 1) (w 1) c.2.1) * Q 2 c.2.2.1 * Q 3 c.2.2.2 = _
              rw [mul_idem3 (H 1) (w 1) (hw_ne 1) (hcubeH 1) c.2.1]
              simp only [mul_smul_comm, smul_mul_assoc]; rfl
      have h2 : H 2 * (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2) =
          (sgn3 c.2.2.1 * w 2) • (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2) := by
        calc H 2 * (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2)
            = Q 0 c.1 * Q 1 c.2.1 * (H 2 * Q 2 c.2.2.1) * Q 3 c.2.2.2 := by
              simp only [← mul_assoc]; rw [hQ_comm_H 2 0, mul_assoc (Q 0 c.1), hQ_comm_H 2 1]; simp only [mul_assoc]
          _ = (sgn3 c.2.2.1 * w 2) • (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2) := by
              change Q 0 c.1 * Q 1 c.2.1 * (H 2 * idem3 (H 2) (w 2) c.2.2.1) * Q 3 c.2.2.2 = _
              rw [mul_idem3 (H 2) (w 2) (hw_ne 2) (hcubeH 2) c.2.2.1]
              simp only [mul_smul_comm, smul_mul_assoc]; rfl
      have h3 : H 3 * (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2) =
          (sgn3 c.2.2.2 * w 3) • (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2) := by
        calc H 3 * (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2)
            = Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * (H 3 * Q 3 c.2.2.2) := by
              calc H 3 * (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2)
                  = (H 3 * Q 0 c.1) * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2 := by simp only [mul_assoc]
                _ = Q 0 c.1 * (H 3 * Q 1 c.2.1) * Q 2 c.2.2.1 * Q 3 c.2.2.2 := by rw [hQ_comm_H]; simp only [mul_assoc]
                _ = Q 0 c.1 * Q 1 c.2.1 * (H 3 * Q 2 c.2.2.1) * Q 3 c.2.2.2 := by rw [hQ_comm_H]; simp only [mul_assoc]
                _ = Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * (H 3 * Q 3 c.2.2.2) := by rw [hQ_comm_H]; simp only [mul_assoc]
          _ = (sgn3 c.2.2.2 * w 3) • (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2) := by
              change Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * (H 3 * idem3 (H 3) (w 3) c.2.2.2) = _
              rw [mul_idem3 (H 3) (w 3) (hw_ne 3) (hcubeH 3) c.2.2.2]
              simp only [mul_smul_comm, smul_mul_assoc]; rfl
      rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      simp only [h, add_mul, h0, h1, h2, h3, evalC, add_smul, sub_self]
    have hprod_ann : ∀ c : Fin 3 × Fin 3 × Fin 3 × Fin 3,
        Polynomial.aeval h P * (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2) = 0 := by
      intro c
      have hmem : evalC c ∈ S := Finset.mem_image_of_mem evalC (Finset.mem_univ c)
      have hP_split : P = (∏ lam ∈ S.erase (evalC c), (Polynomial.X - Polynomial.C lam)) *
          (Polynomial.X - Polynomial.C (evalC c)) := by
        exact (Finset.prod_erase_mul S (fun lam => Polynomial.X - Polynomial.C lam) hmem).symm
      rw [hP_split, map_mul, h_aeval_lin, mul_assoc, h_ann c, mul_zero]
    have hsumQ : ∑ c : Fin 3 × Fin 3 × Fin 3 × Fin 3, (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2) = 1 := by
      simp only [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, show ∑ x : Fin 3, Q 3 x = 1 from sum_idem3 (H 3) (w 3) (hw_ne 3), mul_one]
      simp_rw [← Finset.mul_sum, show ∑ x : Fin 3, Q 2 x = 1 from sum_idem3 (H 2) (w 2) (hw_ne 2), mul_one]
      simp_rw [← Finset.mul_sum, show ∑ x : Fin 3, Q 1 x = 1 from sum_idem3 (H 1) (w 1) (hw_ne 1), mul_one]
      exact sum_idem3 (H 0) (w 0) (hw_ne 0)
    calc Polynomial.aeval h P
        = Polynomial.aeval h P * 1 := (mul_one _).symm
      _ = Polynomial.aeval h P *
            ∑ c : Fin 3 × Fin 3 × Fin 3 × Fin 3, (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2) := by
          rw [hsumQ]
      _ = ∑ c : Fin 3 × Fin 3 × Fin 3 × Fin 3,
            Polynomial.aeval h P * (Q 0 c.1 * Q 1 c.2.1 * Q 2 c.2.2.1 * Q 3 c.2.2.2) := by
          rw [Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero (fun c _ => hprod_ann c)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hprop
  have h9 := hprop 9 (by norm_num)
  have hrhs : ((3 : ℚ) ^ ((9 + 1) / 2) + (-1 : ℚ) ^ 9 * 3 ^ ((9 - 1) / 2)) / 2 = 81 := by
    norm_num
  rw [hrhs] at h9
  have hdeg81 : (minpoly ℂ (PonciniRasmussenB1.h 9)).natDegree = 81 := by
    exact_mod_cast h9
  let g9 : TL9Gen (PonciniRasmussenB1.TL 9) := {
    e := fun i => RingCon.mkₐ ℂ (ringConGen (PonciniRasmussenB1.Relation 9)) (FreeAlgebra.ι ℂ i)
    sq := fun i => Quotient.sound (RingConGen.Rel.of _ _ (PonciniRasmussenB1.Relation.square (n := 9) i))
    adj := fun i j h => Quotient.sound (RingConGen.Rel.of _ _ (PonciniRasmussenB1.Relation.adjacent (n := 9) i j h))
    dist := fun i j h => Quotient.sound (RingConGen.Rel.of _ _ (PonciniRasmussenB1.Relation.distant (n := 9) i j h))
  }
  obtain ⟨P, hP_monic, hP_deg, hP_eval⟩ := aeval_prod_linear_eq_zero g9
  have hle : (minpoly ℂ (PonciniRasmussenB1.h 9)).natDegree ≤ P.natDegree :=
    Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ (PonciniRasmussenB1.h 9) hP_eval) hP_monic.ne_zero
  omega
