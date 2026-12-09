import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

/-!
# Representatives

Part of the formalization of *Gauss's first proof of Quadratic Reciprocity,
remastered* by David B. Leep and Paul Pollack (paper/gauss-reciprocity.pdf).

Section 3, Lemma 3: choose the first coprime member of x₀, x₀-P, x₀-2P.
-/

namespace Gauss

/-- The order matters: a failure at the first candidate bounds the radicand. -/
def representative (P D x₀ : ℤ) : ℤ :=
  if IsCoprime x₀ D then x₀ else if IsCoprime (x₀-P) D then x₀-P else x₀-2*P

private theorem atMostOne {d P x : ℤ} (hd : Prime d) (h2 : ¬ d ∣ 2) (hP : ¬ d ∣ P) :
    (¬ (d ∣ x ∧ d ∣ x-P)) ∧ (¬ (d ∣ x ∧ d ∣ x-2*P)) ∧
    (¬ (d ∣ x-P ∧ d ∣ x-2*P)) := by
  constructor
  · rintro ⟨a,b⟩
    exact hP (by simpa using dvd_sub a b)
  constructor
  · rintro ⟨a,b⟩
    exact (hd.dvd_mul.mp (show d ∣ 2*P by simpa using dvd_sub a b)).elim h2 hP
  · rintro ⟨a,b⟩
    have e : (x-P)-(x-2*P) = P := by ring
    exact hP (e ▸ dvd_sub a b)

private theorem pigeonhole {a b c d e f : Prop}
    (h : ¬(a ∧ b)) (i : ¬(a ∧ c)) (j : ¬(b ∧ c))
    (h' : ¬(d ∧ e)) (i' : ¬(d ∧ f)) (j' : ¬(e ∧ f)) :
    (¬a ∧ ¬d) ∨ (¬b ∧ ¬e) ∨ (¬c ∧ ¬f) := by tauto

theorem representative_coprime {r s P x₀ : ℤ} (hr : Prime r) (hs : Prime s)
    (hr2 : ¬ r ∣ 2) (hs2 : ¬ s ∣ 2) (hrP : ¬ r ∣ P) (hsP : ¬ s ∣ P) :
    IsCoprime (representative P (r*s) x₀) (r*s) := by
  obtain ⟨a,b,c⟩ := atMostOne (x := x₀) hr hr2 hrP
  obtain ⟨d,e,f⟩ := atMostOne (x := x₀) hs hs2 hsP
  have good (x : ℤ) (u : ¬r ∣ x) (v : ¬s ∣ x) : IsCoprime x (r*s) :=
    (hr.coprime_iff_not_dvd.mpr u).symm.mul_right (hs.coprime_iff_not_dvd.mpr v).symm
  unfold representative
  split_ifs with h i
  · exact h
  · exact i
  · rcases pigeonhole a b c d e f with h₀ | h₁ | h₂
    · exact (h (good _ h₀.1 h₀.2)).elim
    · exact (i (good _ h₁.1 h₁.2)).elim
    · exact good _ h₂.1 h₂.2

end Gauss
