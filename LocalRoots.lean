import Lifting
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# LocalRoots

Part of the formalization of *Gauss's first proof of Quadratic Reciprocity,
remastered* by David B. Leep and Paul Pollack (paper/gauss-reciprocity.pdf).

Section 4, proof of Proposition 4: combine Lemma 5 with the Chinese remainder
theorem to obtain a root modulo the factorial modulus.
-/

namespace Gauss

/-- CRT and the two lifting lemmas: local roots at the odd prime divisors,
and A = 1 modulo 8, produce a root at the full modulus. -/
theorem root_of_local {A : ℤ} (eight : A%8=1) (n : ℕ) (nz : n≠0)
    (localRoots : ∀ p : ℕ, p.Prime → p≠2 → p ∣ n → jacobiSym A p = 1) :
    HasRoot A n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p j pr =>
    cases j with
    | zero => simp [HasRoot]
    | succ i =>
      by_cases two : p=2
      · subst p; simpa using lift_two eight (i+1)
      have val := localRoots p pr two (dvd_pow_self p (by omega))
      let : Fact p.Prime := ⟨pr⟩
      obtain ⟨y,hy⟩ := ZMod.isSquare_of_jacobiSym_eq_one val
      have root : HasRoot A p := by
        refine ⟨(y.val : ℤ), Int.modEq_iff_dvd.mp ?_⟩
        apply (ZMod.intCast_eq_intCast_iff ..).mp
        simpa [pow_two] using hy.symm
      have unit : ¬(p:ℤ) ∣ A := by
        intro h
        have zero := (legendreSym.eq_zero_iff p A).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h)
        rw [jacobiSym.legendreSym.to_jacobiSym, val] at zero
        contradiction
      have nd : ¬p ∣ 2 := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).not.mpr two
      push_cast
      exact lift_odd (Nat.prime_iff_prime_int.mp pr) (by exact_mod_cast nd) unit root _
  | coprime a b ha hb cop ia ib =>
    apply root_mul cop
    · exact ia (by omega) fun p pr ne d => localRoots p pr ne (d.trans (dvd_mul_right _ _))
    · exact ib (by omega) fun p pr ne d => localRoots p pr ne (d.trans (dvd_mul_left _ _))

end Gauss
