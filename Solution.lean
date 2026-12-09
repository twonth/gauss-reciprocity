import Engine
import Auxiliary

/-!
# Solution

Part of the formalization of *Gauss's first proof of Quadratic Reciprocity,
remastered* by David B. Leep and Paul Pollack (paper/gauss-reciprocity.pdf).

Theorem 1 and the induction in Section 3. The comparison lemma is in Engine;
the auxiliary prime is constructed in Auxiliary.
-/

namespace Gauss

private def sign (p q : ℕ) : ℤ := (-1)^((p/2)*(q/2))

private theorem signed_symbol {r l : ℕ} (ro : Odd r) (lo : Odd l) :
    jacobiSym (signed r) l = sign r l * jacobiSym r l := by
  have eq : signed r = ZMod.χ₄ r * (r:ℤ) := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]; unfold signed
    have := Nat.odd_iff.mp ro
    split_ifs <;> simp_all
  rw [eq, jacobiSym.mul_left, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp ro),
    jacobiSym.pow_left, symbol_neg_one lo, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp lo),
    ←pow_mul, Nat.mul_comm, sign]

private theorem reverse_signed {p q : ℕ} (po : Odd p) (qo : Odd q)
    (eq : jacobiSym (signed p) q = jacobiSym q p) :
    jacobiSym (signed q) p = jacobiSym p q := by
  rw [signed_symbol po qo] at eq
  rw [signed_symbol qo po, ←eq, ←mul_assoc]
  have sym : sign q p = sign p q := by simp [sign, Nat.mul_comm]
  rw [sym, ←sq]
  have one : sign p q ^ 2 = 1 := by
    unfold sign; rw [←pow_mul, Nat.mul_comm _ 2, pow_mul]; simp
  rw [one,one_mul]

private theorem signed_unit {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) :
    jacobiSym (signed p) q ≠ 0 := by
  apply jacobiSym.ne_zero
  have cop := (Nat.coprime_primes pp qp).mpr ne
  unfold signed; split <;> simpa using cop

/-- Gauss's induction on the larger prime. -/
private theorem induction_step (P : ℕ) (pr : P.Prime) (po : Odd P)
    (q : ℕ) (qp : q.Prime) (qo : Odd q) (qP : q<P) :
    jacobiSym (signed q) P = jacobiSym P q := by
  induction P using Nat.strong_induction_on generalizing q with
  | h P prev =>
    letI : Fact P.Prime := ⟨pr⟩
    have ih : Below P := by
      intro r l hr ro lp lo rP lP ne
      rcases hr with rfl|rp
      · simp [signed]
      rcases lt_or_gt_of_ne ne with rl|lr
      · exact prev l lP lp lo r rp ro rl
      · exact reverse_signed lo ro (prev r rP rp ro l lp lo lr)
    have positive (r : ℕ) (rp : r.Prime) (ro : Odd r) (rP : r<P)
        (val : jacobiSym (signed r) P = 1) : jacobiSym P r = 1 := by
      simpa using engine po ih rp (s:=1) (Or.inl rfl) ro (by decide)
        rP pr.one_lt (by simpa [signed] using val)
    rcases (jacobiSym.trichotomy (signed q) P).resolve_left (signed_unit qp pr qP.ne) with plus|minus
    · rw [plus, positive q qp qo qP plus]
    have big : 5≤P := by have := qp.two_le; have := Nat.odd_iff.mp qo; have := Nat.odd_iff.mp po; omega
    obtain ⟨s,sp,so,sP,sv⟩ := auxiliary pr po big
    have sm : jacobiSym (signed s) P = -1 := by
      rcases (jacobiSym.trichotomy (signed s) P).resolve_left (signed_unit sp pr sP.ne) with plus|neg
      · have := positive s sp so sP plus; omega
      · exact neg
    have equal := engine po ih qp (Or.inr sp) qo so qP sP (by rw [jacobiSym.mul_left,minus,sm]; decide)
    rw [minus,equal,sv]

/-- Gauss's law of quadratic reciprocity for distinct odd primes. -/
theorem quadratic_reciprocity (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : Odd p) (hq : Odd q) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q =
      (-1 : ℤ) ^ (((p - 1) / 2) * ((q - 1) / 2)) := by
  have pp := (Fact.out : p.Prime)
  have qp := (Fact.out : q.Prime)
  have eq : jacobiSym (signed p) q = jacobiSym q p := by
    rcases lt_or_gt_of_ne hpq with pq|qp'
    · exact induction_step q qp hq p pp hp pq
    · exact reverse_signed hq hp (induction_step p pp hp q qp hq qp')
  rw [signed_symbol hp hq] at eq
  have sq := jacobiSym.sq_one (a:=(p:ℤ)) (b:=q) ((Nat.coprime_primes pp qp).mpr hpq)
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym, ←eq]
  rw [show (p-1)/2=p/2 by have := Nat.odd_iff.mp hp;omega,
      show (q-1)/2=q/2 by have := Nat.odd_iff.mp hq;omega]
  change _ = sign p q
  linear_combination sign p q * sq

end Gauss
