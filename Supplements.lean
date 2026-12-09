import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-!
# Supplements

Part of the formalization of *Gauss's first proof of Quadratic Reciprocity,
remastered* by David B. Leep and Paul Pollack (paper/gauss-reciprocity.pdf).

Section 2, Theorem 2: both supplementary laws. Euler's criterion comes from
mathlib; the second law uses the paper's alternating signed representatives.
-/

namespace Gauss

/-- Distinguish the two integral signs after applying Euler's criterion. -/
private theorem sign_of_power {p : ℕ} [Fact p.Prime] (op : Odd p) {a : ℤ} {e : ℕ}
    (unit : (a : ZMod p) ≠ 0) (power : (a : ZMod p)^(p/2) = (-1)^e) :
    legendreSym p a = (-1)^e := by
  have eq := (legendreSym.eq_pow p a).trans power
  have diff : (-1 : ZMod p) ≠ 1 := by
    rw [ne_eq,ZMod.neg_one_eq_one_iff]
    have := (Fact.out : p.Prime).one_lt
    have := Nat.odd_iff.mp op
    omega
  rcases legendreSym.eq_one_or_neg_one p unit with s|s <;>
    rcases Nat.even_or_odd e with par|par <;>
    rw [s,par.neg_one_pow] <;> rw [s,par.neg_one_pow] at eq <;> norm_num at eq ⊢ <;> exact False.elim (diff (by first | exact eq | exact eq.symm))

/-- First supplementary law, from Euler's criterion at -1. -/
theorem supplementary_neg_one (p : ℕ) [Fact p.Prime] (op : Odd p) :
    legendreSym p (-1) = (-1 : ℤ)^((p-1)/2) := by
  apply sign_of_power op (by simp)
  have := Nat.odd_iff.mp op
  simp [show (p-1)/2=p/2 by omega]

/-- Twice the sum of the indices 1 through n. -/
private theorem twice_sum (n : ℕ) : 2*(∑ i : Fin n, (i.val+1)) = n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    nlinarith only [ih]

/-- The alternating representatives -1,2,-3,... permute the nonzero even
residues. Multiplying them and cancelling the half-factorial gives the sign. -/
private theorem even_product (p : ℕ) [Fact p.Prime] (op : Odd p) :
    (2 : ZMod p)^(p/2) = (-1)^((p^2-1)/8) := by
  let n := p/2
  have parity := Nat.odd_iff.mp op
  have pn : p=2*n+1 := by dsimp [n]; omega
  let half (i : Fin n) : Fin n :=
    ⟨(if (i.val+1)%2=0 then (i.val+1)/2 else (p-(i.val+1))/2)-1, by
      have := i.isLt; split <;> omega⟩
  have inject : Function.Injective half := by
    intro i j eq
    have e := congrArg (fun a : Fin n => a.val) eq
    change (if (i.val+1)%2=0 then (i.val+1)/2 else (p-(i.val+1))/2)-1 =
      (if (j.val+1)%2=0 then (j.val+1)/2 else (p-(j.val+1))/2)-1 at e
    clear eq
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    split_ifs at e <;> omega
  let term (i : Fin n) : ZMod p := ((i.val+1 : ℕ) : ZMod p)
  have entry (i : Fin n) : (-1 : ZMod p)^(i.val+1)*term i = 2*term (half i) := by
    have il := i.isLt
    dsimp [term,half]
    split_ifs with even
    · have h : Even (i.val+1) := Nat.even_iff.mpr even
      rw [h.neg_one_pow,one_mul]
      have e : i.val+1=2*((i.val+1)/2-1+1) := by omega
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun m : ℕ => (m : ZMod p)) e
    · have h : Odd (i.val+1) := Nat.odd_iff.mpr (by omega)
      rw [h.neg_one_pow,neg_one_mul]
      have e : 2*((p-(i.val+1))/2-1+1)+(i.val+1)=p := by omega
      have z := congrArg (fun m : ℕ => (m : ZMod p)) e
      push_cast at z ⊢
      rw [ZMod.natCast_self] at z
      linear_combination -z
  have prod := Fintype.prod_bijective half (Finite.injective_iff_bijective.mp inject)
    (fun i => (-1 : ZMod p)^(i.val+1)*term i) (fun j => 2*term j) entry
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum] at prod
  have unit : (∏ i : Fin n, term i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply (ZMod.natCast_eq_zero_iff (i.val+1) p).not.mpr
    intro d
    have := Nat.le_of_dvd (by omega : 0 < (i.val+1 : ℕ)) d
    have := i.isLt; omega
  have e := twice_sum n
  have square : p^2=4*(n*(n+1))+1 := by rw [pn]; ring
  have sum : (∑ i : Fin n, (i.val+1))=(p^2-1)/8 := by omega
  rw [←sum]
  exact (mul_right_cancel₀ unit prod).symm

/-- Second supplementary law, by the paper's even-residue product. -/
theorem supplementary_two (p : ℕ) [Fact p.Prime] (op : Odd p) :
    legendreSym p 2 = (-1 : ℤ)^((p^2-1)/8) := by
  apply sign_of_power op _ (by simpa using even_product p op)
  have p2 : ¬p ∣ 2 := by
    intro h; have := Nat.le_of_dvd (by decide : 0<2) h
    have := (Fact.out : p.Prime).two_le; have := Nat.odd_iff.mp op; omega
  simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr p2

private theorem eight_sign (p : ℕ) (op : Odd p) :
    (-1 : ℤ)^((p^2-1)/8) = ZMod.χ₈ p := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  let k := p/8
  have eq : p=8*k+p%8 := by dsimp [k];omega
  have odd := Nat.odd_iff.mp op
  have cases : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
  rcases cases with r|r|r|r <;> rw [r] at eq <;>
    have sq := congrArg (fun t : ℕ => t^2) eq <;> change p^2 = _ at sq <;> ring_nf at sq <;>
    rcases Nat.even_or_odd ((p^2-1)/8) with e|e <;> rw [e.neg_one_pow] <;>
    simp [r,odd] <;> first | have := Nat.even_iff.mp e; omega | have := Nat.odd_iff.mp e; omega

theorem symbol_neg_one {n : ℕ} (odd : Odd n) : jacobiSym (-1) n = ZMod.χ₄ n := by
  apply jacobiSym.value_at (-1) ZMod.χ₄.toMonoidHom _ odd
  intro p prime ne
  let : Fact p.Prime := ⟨prime⟩
  have o := prime.odd_of_ne_two ne
  rw [supplementary_neg_one p o]
  change _ = ZMod.χ₄ p
  rw [ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp o)]
  have := Nat.odd_iff.mp o
  rw [show (p-1)/2=p/2 by omega]

theorem symbol_two {n : ℕ} (odd : Odd n) : jacobiSym 2 n = ZMod.χ₈ n := by
  apply jacobiSym.value_at 2 ZMod.χ₈.toMonoidHom _ odd
  intro p prime ne
  let : Fact p.Prime := ⟨prime⟩
  have o := prime.odd_of_ne_two ne
  exact (supplementary_two p o).trans (eight_sign p o)

end Gauss
