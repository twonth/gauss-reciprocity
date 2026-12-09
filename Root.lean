import Representatives
import Bounds
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Root

Part of the formalization of *Gauss's first proof of Quadratic Reciprocity,
remastered* by David B. Leep and Paul Pollack (paper/gauss-reciprocity.pdf).

Section 3, Lemma 3: the odd initial root and a coprime lift with 0 < |k| < P.
-/

namespace Gauss

/-- Positive odd representative of a nonzero square root modulo an odd prime. -/
theorem odd_root {P : ℕ} [Fact P.Prime] (po : Odd P) {A : ℤ}
    (h : jacobiSym A P = 1) :
    ∃ x : ℤ, 0 < x ∧ x < P ∧ Odd x ∧ A ≡ x^2 [ZMOD (P:ℤ)] := by
  obtain ⟨y,hy⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  have hn : y ≠ 0 := by
    rintro rfl
    have hz : (A : ZMod P) = 0 := by simpa using hy
    rw [← jacobiSym.legendreSym.to_jacobiSym, (legendreSym.eq_zero_iff P A).2 hz] at h
    contradiction
  let t : ℤ := y.val
  have ht : 0 < t := by
    dsimp [t]; exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_ne_zero y).mpr hn)
  have lt : t < P := by dsimp [t]; exact_mod_cast y.val_lt
  have eq : A ≡ t^2 [ZMOD (P:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    simpa [t, pow_two] using hy
  by_cases odd : Odd t
  · exact ⟨t,ht,lt,odd,eq⟩
  have po' := Int.odd_iff.mp po.natCast
  refine ⟨P-t,by omega,by omega, Int.odd_iff.mpr (by rw [Int.odd_iff] at odd; omega), eq.trans ?_⟩
  exact Int.modEq_iff_dvd.mpr ⟨P-2*t,by ring⟩

private theorem good_one {r P x : ℤ} (pr : Prime r) (nd : ¬r ∣ P) :
    IsCoprime (representative P r x) r := by
  unfold representative
  split_ifs with a b
  · exact a
  · exact b
  · exfalso
    have c := mt (fun h => (pr.coprime_iff_not_dvd.mpr h).symm) a
    have d := mt (fun h => (pr.coprime_iff_not_dvd.mpr h).symm) b
    exact nd (by simpa using dvd_sub (not_not.mp c) (not_not.mp d))

/-- The selected root simultaneously avoids both factors and gives a nonzero,
strictly smaller quotient. The multiplier is 1 at even roots and 4 at odd roots. -/
theorem small_quotient {P r s : ℕ} [Fact P.Prime] (ro : Odd r) (so : Odd s)
    (pr : r.Prime) (ps : s=1 ∨ s.Prime) (rP : r<P) (sP : s<P) {A : ℤ}
    (size : |A| = (r:ℤ)*s) (one : A%4=1) (po : Odd P) (root : jacobiSym A P=1) :
    ∃ x k : ℤ, IsCoprime x ((r:ℤ)*s) ∧ k≠0 ∧ |k|<P ∧
      x^2-A = (if Odd x then 4 else 1)*(P:ℤ)*k := by
  obtain ⟨t,ht,lt,ot,et⟩ := odd_root po root
  have avoid {q : ℕ} (hq : q.Prime) (qo : Odd q) (qp : q<P) :
      (¬(q:ℤ) ∣ 2) ∧ (¬(q:ℤ) ∣ P) := by
    constructor
    · have hq2 : ¬q ∣ 2 := fun h => (by have := Nat.odd_iff.mp qo; omega : q ≠ 2) ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
      exact_mod_cast hq2
    · have hn := (Nat.prime_dvd_prime_iff_eq hq (Fact.out : P.Prime)).not.mpr (ne_of_lt qp)
      exact_mod_cast hn
  let x := representative P ((r:ℤ)*s) t
  have xr : IsCoprime x ((r:ℤ)*s) := by
    rcases ps with rfl | ps
    · simpa [x] using good_one (x := t) (Nat.prime_iff_prime_int.mp pr) (avoid pr ro rP).2
    · exact representative_coprime (Nat.prime_iff_prime_int.mp pr) (Nat.prime_iff_prime_int.mp ps)
        (avoid pr ro rP).1 (avoid ps so sP).1 (avoid pr ro rP).2 (avoid ps so sP).2
  have cases : x=t ∨ (¬IsCoprime t ((r:ℤ)*s) ∧ (x=t-P ∨ x=t-2*P)) := by
    dsimp [x, representative]; split_ifs <;> simp_all
  have xd : (P:ℤ) ∣ x^2-A := by
    apply Int.modEq_iff_dvd.mp (et.trans ?_)
    rcases cases with e | ⟨_,e|e⟩
    · rw [e]
    · exact Int.modEq_iff_dvd.mpr ⟨P-2*t,by rw [e]; ring⟩
    · exact Int.modEq_iff_dvd.mpr ⟨4*P-4*t,by rw [e]; ring⟩
  have cp4 : IsCoprime (4:ℤ) P := by
    have c : Nat.Coprime 2 P := Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp po; omega)
    exact (show IsCoprime ((2:ℤ)^2) P from c.isCoprime.pow_left)
  have mult : (if Odd x then 4 else 1)*(P:ℤ) ∣ x^2-A := by
    split_ifs with o
    · exact cp4.mul_dvd (by have := Int.sq_emod_four_eq_one_of_odd o; omega) xd
    · simpa
  obtain ⟨k,eq⟩ := mult
  have rpos := pr.pos
  have spos : 0<s := ps.elim (fun h => by omega) Nat.Prime.pos
  have rgt := pr.one_lt
  have pn : (0:ℤ)<P := by omega
  have nz : k ≠ 0 := by
    rintro rfl
    have E : x^2=A := sub_eq_zero.mp (by simpa using eq)
    have dvdR : (r:ℤ) ∣ A := by
      have hh : (r:ℤ) ∣ |A| := size ▸ dvd_mul_right _ _
      simpa using hh
    have d := (Nat.prime_iff_prime_int.mp pr).dvd_of_dvd_pow (E.symm ▸ dvdR)
    exact (Nat.prime_iff_prime_int.mp pr).coprime_iff_not_dvd.mp xr.of_mul_right_left.symm d
  refine ⟨x,k,xr,nz,?_,eq⟩
  apply quotient_bounds ht lt
  rcases cases with e | ⟨bad, opts⟩
  · left
    refine ⟨by simpa [e,ot] using eq.symm, ?_⟩
    rw [size, pow_two]
    exact (mul_lt_mul_of_pos_right (show (r:ℤ)<P by exact_mod_cast rP) (show (0:ℤ)<s by omega)).trans (mul_lt_mul_of_pos_left (show (s:ℤ)<P by exact_mod_cast sP) pn)
  have bound : |A| < t*P := by
    rw [size]
    by_cases dr : (r:ℤ) ∣ t
    · exact rejected_bound ht (by positivity) dr (by exact_mod_cast sP) pn
    have cr := ((Nat.prime_iff_prime_int.mp pr).coprime_iff_not_dvd.mpr dr).symm
    rcases ps with rfl | ps
    · exact False.elim (bad (by simpa using cr))
    have ds : (s:ℤ) ∣ t := by
      by_contra no
      exact bad (cr.mul_right ((Nat.prime_iff_prime_int.mp ps).coprime_iff_not_dvd.mpr no).symm)
    rw [mul_comm (r:ℤ)]
    exact rejected_bound ht (by positivity) ds (by exact_mod_cast rP) pn
  have pOdd : Odd (P:ℤ) := po.natCast
  rcases opts with e|e
  · right; left
    have no : ¬Odd x := by rw [e, Int.odd_iff]; have := Int.odd_iff.mp ot; have := Int.odd_iff.mp pOdd; omega
    exact ⟨by rw [if_neg no, one_mul, e] at eq; exact eq.symm,bound⟩
  · right; right
    have yes : Odd x := by rw [e,Int.odd_iff]; have := Int.odd_iff.mp ot; omega
    exact ⟨by rw [if_pos yes,e] at eq; exact eq.symm,bound⟩

end Gauss
