import Supplements
import Factorial

/-!
# Auxiliary

Part of the formalization of *Gauss's first proof of Quadratic Reciprocity,
remastered* by David B. Leep and Paul Pollack (paper/gauss-reciprocity.pdf).

Section 4: use P-2 for P = 5, 7 (mod 8), P-8 for P = 3 (mod 8), and
Proposition 4 for P = 1 (mod 8). The latter is Tate's bound, with the proof
by David B. Leep described in the paper.
-/

namespace Gauss

theorem symbol_unit {p q : ℕ} (p' : p.Prime) (q' : q.Prime) (ne : p ≠ q) :
    jacobiSym p q ≠ 0 := by
  apply jacobiSym.ne_zero
  exact (Nat.coprime_primes p' q').mpr ne

/-- Tate's sharp bound, by Leep's factorial argument. -/
theorem tate {P : ℕ} (pr : P.Prime) (hp : P%8=1) :
    ∃ s : ℕ, s.Prime ∧ Odd s ∧ s^2<P ∧ jacobiSym P s = -1 := by
  let t := P.sqrt
  let h := (t+1)/2
  have ts : t^2 ≤ P := Nat.sqrt_le' P
  have strict : t^2 < P := lt_of_le_of_ne ts fun e => pr.prime.not_isSquare ⟨t, by simpa [pow_two] using e.symm⟩
  have upper : P < (t+1)^2 := Nat.lt_succ_sqrt' P
  have tp : 1 ≤ t := Nat.le_sqrt'.mpr (by have := pr.pos; norm_num; omega)
  have hh : 0<h := by dsimp [h]; omega
  have low : 2*(h:ℤ)-1 ≤ t := by dsimp [h]; omega
  have high : (t:ℤ)+1 ≤ 2*h+1 := by dsimp [h]; omega
  have lo : (2*(h:ℤ)-1)^2 < P := lt_of_le_of_lt (by gcongr <;> omega) (by exact_mod_cast strict : (t:ℤ)^2<P)
  have hi : (P:ℤ) < (2*(h:ℤ)+1)^2 := lt_of_lt_of_le (by exact_mod_cast upper : (P:ℤ)<((t:ℤ)+1)^2) (by gcongr)
  by_contra absent
  apply factorial_contradiction (A:=(P:ℤ)/4) (by omega) hh lo hi
  have root := root_of_local (A:=(P:ℤ)) (by omega) (4*(2*h).factorial) (by positivity) (by
    intro s ps ne div
    have nd : ¬s ∣ 2 := (Nat.prime_dvd_prime_iff_eq ps Nat.prime_two).not.mpr ne
    have nf : ¬s ∣ 4 := fun d => ((ps.dvd_mul.mp (show s ∣ 2*2 from d)).elim nd nd)
    have le := ps.dvd_factorial.mp ((ps.dvd_mul.mp div).resolve_left nf)
    have so := ps.odd_of_ne_two ne
    have par := Nat.odd_iff.mp so
    have st : s ≤ t := by dsimp [h] at le; omega
    have small : s^2<P := lt_of_le_of_lt (by gcongr) strict
    have sp : s<P := by nlinarith [ps.two_le]
    rcases jacobiSym.trichotomy (P:ℤ) s with v|v|v
    all_goals first | exact v | exact False.elim (symbol_unit pr ps (by omega) v) | exact False.elim (absent ⟨s,ps,so,small,v⟩))
  simpa using root

private theorem prime_factor {a : ℕ} {u : ℤ} (odd : Odd a) (val : jacobiSym u a = -1) :
    ∃ s : ℕ, s.Prime ∧ Odd s ∧ s ∣ a ∧ jacobiSym u s = -1 := by
  obtain ⟨s,pr,div,v⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one val
  exact ⟨s,pr,pr.odd_of_ne_two (by rintro rfl; have := Nat.odd_iff.mp odd; omega),div,v⟩

/-- Extract an auxiliary prime from `P - c`, for `c = 2` or `c = 8`. -/
private theorem auxiliary_of_sub {P c : ℕ} (cp : 0<c) (hc : c<P)
    (hm : (P-c)%8=3 ∨ (P-c)%8=5)
    (hv : ∀ s : ℕ, Odd s → jacobiSym (c:ℤ) s = jacobiSym 2 s) :
    ∃ s : ℕ, s.Prime ∧ Odd s ∧ s<P ∧ jacobiSym P s = -1 := by
  have ao : Odd (P-c) := Nat.odd_iff.mpr (by omega)
  have v : jacobiSym 2 (P-c) = -1 := by
    rw [symbol_two ao, ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  obtain ⟨s,ps,so,sd,sv⟩ := prime_factor ao v
  have le := Nat.le_of_dvd (by omega : 0<P-c) sd
  refine ⟨s,ps,so,by omega,?_⟩
  have div : (s:ℤ) ∣ (P:ℤ)-c := by
    rw [← Nat.cast_sub (Nat.le_of_lt hc)]
    exact_mod_cast sd
  have congr : (P:ℤ) ≡ c [ZMOD (s:ℤ)] :=
    Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr div)
  rw [jacobiSym.mod_left' congr, hv s so, sv]

/-- Section 4: the `P - 2`, `P - 8`, and Proposition 4 auxiliary-prime constructions. -/
theorem auxiliary {P : ℕ} (pr : P.Prime) (po : Odd P) (big : 5 ≤ P) :
    ∃ s : ℕ, s.Prime ∧ Odd s ∧ s<P ∧ jacobiSym P s = -1 := by
  have parity := Nat.odd_iff.mp po
  by_cases one : P%8=1
  · obtain ⟨s,ps,so,small,v⟩ := tate pr one
    exact ⟨s,ps,so,by nlinarith [ps.two_le],v⟩
  by_cases five_seven : P%8=5 ∨ P%8=7
  · exact auxiliary_of_sub (c:=2) (by omega) (by omega) (by omega) (by intros; rfl)
  have three : P%8=3 := by omega
  have large : 11≤P := by omega
  apply auxiliary_of_sub (c:=8) (by omega) (by omega) (by omega)
  intro s so
  change jacobiSym (8:ℤ) s = jacobiSym 2 s
  have eight : (8:ℤ)=2^3 := by norm_num
  rw [eight, jacobiSym.pow_left]
  rcases jacobiSym.trichotomy (2:ℤ) s with h|h|h <;> simp [h]

end Gauss
