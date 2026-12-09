import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Ring

/-!
# Descent

Part of the formalization of *Gauss's first proof of Quadratic Reciprocity,
remastered* by David B. Leep and Paul Pollack (paper/gauss-reciprocity.pdf).

Section 3, Lemma 3: signed integers, the induction hypothesis, and equation (4).
-/

namespace Gauss

/-- The associate of an odd integer that is 1 modulo 4. -/
def signed (a : ℕ) : ℤ := if a % 4 = 1 then a else -(a : ℤ)

/-- Reciprocity below the prime currently under consideration. The denominator
one is included via the Jacobi symbol's empty-product convention. -/
def Below (P : ℕ) : Prop :=
  ∀ r l : ℕ, (r = 1 ∨ r.Prime) → Odd r → l.Prime → Odd l →
    r < P → l < P → r ≠ l → jacobiSym (signed r) l = jacobiSym l r

private theorem eq_of_symbol_product {a b : ℤ} {p : ℕ}
    (h : jacobiSym a p * jacobiSym b p = 1) : jacobiSym a p = jacobiSym b p := by
  rcases jacobiSym.trichotomy a p with v|v|v <;> simp_all <;> omega

/-- Odd prime factors of the smaller quotient give the same character at r and s. -/
theorem prime_step {P r s l : ℕ} {x : ℤ} (ih : Below P)
    (hr : r = 1 ∨ r.Prime) (hs : s = 1 ∨ s.Prime) (ro : Odd r) (so : Odd s)
    (hl : l.Prime) (lo : Odd l) (rP : r < P) (sP : s < P) (lP : l < P)
    (rl : r ≠ l) (sl : s ≠ l) (cop : x.gcd l = 1)
    (root : signed r * signed s ≡ x^2 [ZMOD (l : ℤ)]) :
    jacobiSym l r = jacobiSym l s := by
  rw [← ih r l hr ro hl lo rP lP rl, ← ih s l hs so hl lo sP lP sl]
  apply eq_of_symbol_product
  rw [← jacobiSym.mul_left, jacobiSym.mod_left' root, jacobiSym.sq_one' cop]

/-- Assemble the character identity for k from its sign and prime factors. -/
theorem quotient_symbols {r s : ℕ} {k : ℤ} (hk : k ≠ 0)
    (neg : k < 0 → jacobiSym (-1) r = jacobiSym (-1) s)
    (factors : ∀ l : ℕ, l.Prime → (l : ℤ) ∣ k → jacobiSym l r = jacobiSym l s) :
    jacobiSym k r = jacobiSym k s := by
  have natPart (n : ℕ) : n ≠ 0 → (n : ℤ) ∣ k → jacobiSym n r = jacobiSym n s := by
    induction n using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul p a hp ih =>
      intro hpa hd
      rw [Nat.cast_mul] at hd ⊢
      rw [jacobiSym.mul_left, jacobiSym.mul_left,
        factors p hp (dvd_trans (dvd_mul_right _ _) hd),
        ih (by intro h; simp [h] at hpa) (dvd_trans (dvd_mul_left _ _) hd)]
  have h := natPart k.natAbs (by simpa using hk) (by simp)
  rcases le_or_gt 0 k with hpos | hneg
  · simpa [Int.natCast_natAbs, abs_of_nonneg hpos] using h
  · rw [Int.natCast_natAbs, abs_of_neg hneg] at h
    calc jacobiSym k r = jacobiSym ((-1)*(-k)) r := by simp
         _ = jacobiSym ((-1)*(-k)) s := by
           rw [jacobiSym.mul_left, jacobiSym.mul_left, neg hneg, h]
         _ = jacobiSym k s := by simp

/-- Remove the quotient from the two equations after its characters agree. -/
theorem finish_descent {P k : ℤ} {r s : ℕ}
    (hr : jacobiSym (P*k) r = 1) (hs : jacobiSym (P*k) s = 1)
    (hk : jacobiSym k r = jacobiSym k s) : jacobiSym P r = jacobiSym P s := by
  rw [jacobiSym.mul_left] at hr hs
  rw [hk] at hr
  rcases jacobiSym.trichotomy k s with v|v|v <;> simp_all <;> omega

end Gauss
