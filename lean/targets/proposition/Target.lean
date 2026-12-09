import Mathlib.Algebra.FreeAlgebra
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.Congruence.Basic

open scoped BigOperators

/-- The generator at the zero-based index `i` represents the paper's `e_(i+1)`. -/
abbrev PonciniRasmussenB1.Free (n : ℕ) := FreeAlgebra ℂ (Fin (n - 1))

/-- The relations (4.6)–(4.8) for the specialization β = 0. -/
inductive PonciniRasmussenB1.Relation (n : ℕ) :
    PonciniRasmussenB1.Free n → PonciniRasmussenB1.Free n → Prop
  | square (i : Fin (n - 1)) :
      Relation n (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ i) 0
  | adjacent (i j : Fin (n - 1)) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
      Relation n (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ i)
        (FreeAlgebra.ι ℂ i)
  | distant (i j : Fin (n - 1)) (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
      Relation n (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j)
        (FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ i)

/-- The algebra TL_n(0) from the presentation in Section 4.1. -/
abbrev PonciniRasmussenB1.TL (n : ℕ) :=
  (ringConGen (PonciniRasmussenB1.Relation n)).Quotient

/-- The principal Hamiltonian in (4.69). -/
noncomputable def PonciniRasmussenB1.h (n : ℕ) : PonciniRasmussenB1.TL n :=
  -(∑ i : Fin (n - 1), RingCon.mkₐ ℂ (ringConGen (PonciniRasmussenB1.Relation n))
    (FreeAlgebra.ι ℂ i))

/-- Conjecture B.1, equation (B.13), of arXiv:2206.14462v2. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ((minpoly ℂ (PonciniRasmussenB1.h n)).natDegree : ℚ) =
      ((3 : ℚ) ^ ((n + 1) / 2) + (-1 : ℚ) ^ n * 3 ^ ((n - 1) / 2)) / 2
