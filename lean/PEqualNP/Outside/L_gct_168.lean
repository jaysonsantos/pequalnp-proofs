import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_168 : ∀ (K : Type) [Field K] (O : ValuationSubring K) (a b c : K), a * b * c = 1 → (a ∈ O.nonunits ∨ b ∈ O.nonunits ∨ c ∈ O.nonunits) → (a ∉ O ∨ b ∉ O ∨ c ∉ O) := by
  intro K _ O a b c h hn
  by_contra hc
  simp only [not_or, not_not] at hc
  obtain ⟨ha, hb, hc⟩ := hc
  have a0 : a ≠ 0 := by rintro rfl; simp at h
  have b0 : b ≠ 0 := by rintro rfl; simp at h
  have c0 : c ≠ 0 := by rintro rfl; simp at h
  rcases hn with hn | hn | hn <;> rw [ValuationSubring.mem_nonunits_iff_or] at hn
  · rcases hn with hn | hn
    · exact a0 hn
    · exact hn (by rw [← eq_inv_of_mul_eq_one_left (show (b * c) * a = 1 by rw [← h]; ring)]; exact O.mul_mem _ _ hb hc)
  · rcases hn with hn | hn
    · exact b0 hn
    · exact hn (by rw [← eq_inv_of_mul_eq_one_left (show (a * c) * b = 1 by rw [← h]; ring)]; exact O.mul_mem _ _ ha hc)
  · rcases hn with hn | hn
    · exact c0 hn
    · exact hn (by rw [← eq_inv_of_mul_eq_one_left (show (a * b) * c = 1 by rw [← h])]; exact O.mul_mem _ _ ha hb)
