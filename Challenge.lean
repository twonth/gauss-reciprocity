import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Challenge

Part of the formalization of *Gauss's first proof of Quadratic Reciprocity,
remastered* by David B. Leep and Paul Pollack (paper/gauss-reciprocity.pdf).

Independent statements of Theorems 1 and 2 for Comparator. The intentional
placeholders specify the statements; Solution supplies the checked proofs.
-/

/-- Gauss's law of quadratic reciprocity for distinct odd primes. -/
theorem Gauss.quadratic_reciprocity (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : Odd p) (hq : Odd q) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q =
      (-1 : ℤ) ^ (((p - 1) / 2) * ((q - 1) / 2)) := by
  sorry

/-- The first supplementary law. -/
theorem Gauss.supplementary_neg_one (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    legendreSym p (-1) = (-1 : ℤ) ^ ((p - 1) / 2) := by
  sorry

/-- The second supplementary law. -/
theorem Gauss.supplementary_two (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    legendreSym p 2 = (-1 : ℤ) ^ ((p ^ 2 - 1) / 8) := by
  sorry
