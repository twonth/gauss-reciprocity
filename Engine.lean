import Supplements
import Root
import Descent

/-!
# Engine

Part of the formalization of *Gauss's first proof of Quadratic Reciprocity,
remastered* by David B. Leep and Paul Pollack (paper/gauss-reciprocity.pdf).

Section 3, Lemma 3: compare (P/r) and (P/s), including s = 1.
-/

namespace Gauss

@[simp] theorem abs_signed (n : ℕ) : |signed n| = n := by
  unfold signed; split <;> simp

theorem signed_mod_four {n : ℕ} (odd : Odd n) : signed n % 4 = 1 := by
  have := Nat.odd_iff.mp odd
  unfold signed; split <;> omega

private theorem eight_signed (n : ℕ) : ZMod.χ₈ (signed n : ZMod 8) = ZMod.χ₈ n := by
  have h : ZMod.χ₈ (-1) = 1 := by decide
  unfold signed; split
  · simp
  · push_cast
    rw [show -(n : ZMod 8) = (-1)*(n:ZMod 8) by ring, map_mul, h, one_mul]

/-- Comparison lemma, including the denominator-one case. -/
theorem engine {P r s : ℕ} [Fact P.Prime] (po : Odd P) (ih : Below P)
    (pr : r.Prime) (ps : s=1 ∨ s.Prime) (ro : Odd r) (so : Odd s)
    (rP : r<P) (sP : s<P) (root : jacobiSym (signed r * signed s) P = 1) :
    jacobiSym P r = jacobiSym P s := by
  let A := signed r * signed s
  have size : |A| = (r:ℤ)*s := by simp [A,abs_mul]
  have one : A%4=1 := by dsimp [A]; rw [Int.mul_emod, signed_mod_four ro, signed_mod_four so]; decide
  obtain ⟨x,k,cop,nz,small,eq⟩ := small_quotient ro so pr ps rP sP size one po root
  let c : ℤ := if Odd x then 4 else 1
  change x^2-A=c*P*k at eq
  have cp : 0<c := by dsimp [c]; split <;> decide
  have pp := (Fact.out : P.Prime).pos
  have rp := pr.pos
  have sp : 0<s := ps.elim (fun h => by omega) Nat.Prime.pos
  have recover (n : ℕ) (o : Odd n) (nd : (n:ℤ) ∣ A) (cx : IsCoprime x (n:ℤ)) :
      jacobiSym ((P:ℤ)*k) n = 1 := by
    have e : x^2 ≡ c*((P:ℤ)*k) [ZMOD (n:ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      convert dvd_neg.mpr nd using 1 <;> linarith only [eq, (mul_assoc c (P:ℤ) k)]
    have v := jacobiSym.mod_left' e
    rw [jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp cx), jacobiSym.mul_left] at v
    have u : jacobiSym c n = 1 := by dsimp [c]; split <;> simp [jacobiSym.at_four o]
    simpa [u] using v.symm
  have dr : (r:ℤ) ∣ A := by rw [←dvd_abs, size]; exact dvd_mul_right _ _
  have ds : (s:ℤ) ∣ A := by rw [←dvd_abs, size]; exact dvd_mul_left _ _
  apply finish_descent (recover r ro dr cop.of_mul_right_left) (recover s so ds cop.of_mul_right_right)
  apply quotient_symbols nz
  · intro neg
    have hpos : 0<A := by nlinarith [mul_neg_of_pos_of_neg (mul_pos cp (show (0:ℤ)<P by omega)) neg, sq_nonneg x]
    rw [symbol_neg_one ro,symbol_neg_one so,ZMod.χ₄_nat_eq_if_mod_four,
      ZMod.χ₄_nat_eq_if_mod_four, Nat.odd_iff.mp ro,Nat.odd_iff.mp so]
    dsimp [A,signed] at hpos
    split_ifs at * <;> simp_all <;> nlinarith [mul_pos (show (0:ℤ)<r by omega) (show (0:ℤ)<s by omega)]
  · intro l pl lk
    have ld : (l:ℤ) ∣ x^2-A := eq ▸ lk.trans (dvd_mul_left _ _)
    by_cases two : l=2
    · subst l
      have ox : Odd x := by
        by_contra no
        have b : c = 1 := if_neg no
        rw [b,one_mul] at eq
        have even : (2:ℤ) ∣ x^2-A := eq ▸ lk.trans (dvd_mul_left _ _)
        have := Int.sq_emod_four x
        rw [Int.odd_iff] at no
        omega
      obtain ⟨j,hj⟩ := lk
      have eight : (8:ℤ) ∣ x^2-A := ⟨P*j,by rw [eq,show c=4 from if_pos ox,hj];ring⟩
      have y := Int.eight_dvd_sq_sub_one_of_odd ox
      have am : A%8=1 := by omega
      have ad : (A:ZMod 8)=1 := (ZMod.intCast_eq_intCast_iff A 1 8).mpr am
      have mult := congrArg ZMod.χ₈ ad
      simp only [A, Int.cast_mul, map_mul, eight_signed, map_one] at mult
      rw [← symbol_two ro, ← symbol_two so] at mult
      rcases jacobiSym.trichotomy 2 r with z|z|z <;> simp_all <;> omega
    · have lp := Nat.prime_iff_prime_int.mp pl
      have lx : ¬(l:ℤ) ∣ x := by
        intro div
        have dA : (l:ℤ) ∣ A := by
          have d2 := div.trans (dvd_pow_self x (by decide : 2≠0))
          simpa using dvd_sub d2 ld
        exact lp.not_isUnit (cop.isUnit_of_dvd' div (size ▸ (show (l:ℤ) ∣ |A| by simpa using dA)))
      have lc := (lp.coprime_iff_not_dvd.mpr lx).symm
      have lP : l<P := by
        have le := Int.le_of_dvd (abs_pos.mpr nz) (show (l:ℤ) ∣ |k| by simpa using lk)
        omega
      have different (n : ℕ) (nd : (n:ℤ) ∣ A) : n≠l := by
        rintro rfl
        exact lx (lp.dvd_of_dvd_pow (by simpa using dvd_add ld nd))
      exact prime_step ih (Or.inr pr) ps ro so pl (pl.odd_of_ne_two two)
        rP sP lP (different r dr) (different s ds) (Int.isCoprime_iff_gcd_eq_one.mp lc)
        (Int.modEq_iff_dvd.mpr ld)

end Gauss
