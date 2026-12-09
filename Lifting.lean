import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Lifting

Part of the formalization of *Gauss's first proof of Quadratic Reciprocity,
remastered* by David B. Leep and Paul Pollack (paper/gauss-reciprocity.pdf).

Section 4, Lemma 5(a) and (b): square roots at odd prime powers and powers of 2.
The final lemma combines roots by the Chinese remainder theorem.
-/

namespace Gauss

/-- An integral square root modulo n (divisibility avoids repeated casts). -/
def HasRoot (A n : ℤ) := ∃ x : ℤ, n ∣ A - x^2

/-- Lift an odd-prime root one digit. The Bezout coefficient inverts 2x. -/
theorem lift_odd {A p : ℤ} (hp : Prime p) (h2 : ¬ p ∣ 2) (unit : ¬p ∣ A)
    (base : HasRoot A p) (j : ℕ) : HasRoot A (p^j) := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    cases j with
    | zero => simpa using base
    | succ i =>
      obtain ⟨x,c,hc⟩ := ih
      have pn : p ∣ p^(i+1) := dvd_pow_self p (by omega)
      have px : ¬p ∣ x := by
        intro h
        have hsq : p ∣ x^2 := h.trans (dvd_pow_self x (by decide : 2 ≠ 0))
        have hd : p ∣ A-x^2 := hc ▸ pn.trans (dvd_mul_right _ _)
        exact unit (by simpa using dvd_add hd hsq)
      obtain ⟨u,v,bez⟩ := hp.coprime_iff_not_dvd.mpr (mt hp.dvd_mul.mp (not_or.mpr ⟨h2,px⟩))
      obtain ⟨d,hd⟩ := pn
      refine ⟨x+p^(i+1)*(v*c), u*c-d*(v*c)^2, ?_⟩
      rw [pow_succ p (i+1)]
      linear_combination hc - p^(i+1)*c*bez - p^(i+1)*(v*c)^2*hd

/-- Above modulus 8, adding half the modulus toggles the next bit. -/
theorem lift_two {A : ℤ} (hA : A % 8 = 1) (j : ℕ) : HasRoot A (2^j) := by
  induction j with
  | zero => exact ⟨1,by simp⟩
  | succ j ih =>
    by_cases small : j < 3
    · interval_cases j <;> refine ⟨1, ?_⟩ <;> norm_num <;> omega
    obtain ⟨i,rfl⟩ : ∃ i, j = i+3 := ⟨j-3,by omega⟩
    obtain ⟨x,c,hc⟩ := ih
    have H : A-x^2 = 8*2^i*c := by convert hc using 1 <;> ring
    have oddx : x % 2 = 1 := by
      have h4 : (4:ℤ) ∣ A-x^2 := ⟨2*2^i*c, by linear_combination H⟩
      have h := Int.sq_emod_four x
      omega
    obtain ⟨b,hb⟩ : ∃ b, x = 2*b+1 := ⟨x/2, by omega⟩
    refine ⟨x+4*2^i*c, -b*c-2^i*c^2, ?_⟩
    rw [hb] at H ⊢
    linear_combination (norm := ring_nf) H

/-- Combine roots modulo coprime factors. -/
theorem root_mul {A : ℤ} {m n : ℕ} (co : m.Coprime n)
    (hm : HasRoot A m) (hn : HasRoot A n) : HasRoot A (m*n : ℕ) := by
  obtain ⟨x,hx⟩ := hm
  obtain ⟨y,hy⟩ := hn
  obtain ⟨u,v,h⟩ := (co.isCoprime)
  let z := x*(v*n)+y*(u*m)
  have ex : z-x = (m:ℤ)*(u*(y-x)) := by dsimp [z]; linear_combination x*h
  have ey : z-y = (n:ℤ)*(v*(x-y)) := by dsimp [z]; linear_combination y*h
  have step (d w t : ℤ) (hd : d ∣ A-w^2) (ht : z-w=d*t) : d ∣ A-z^2 := by
    obtain ⟨c,hc⟩ := hd
    exact ⟨c-t*(z+w),by linear_combination hc - (z+w)*ht⟩
  refine ⟨z, ?_⟩
  push_cast
  exact (co.isCoprime).mul_dvd (step _ _ _ hx ex) (step _ _ _ hy ey)

end Gauss
