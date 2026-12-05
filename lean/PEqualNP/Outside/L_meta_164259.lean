import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164259

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [12, 1]⟩], 13⟩

end PEqualNP.Outside.L_meta_164259

open PEqualNP.Outside.L_meta_164259 in
theorem PEqualNP.Outside.L_meta_164259 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216979900140683263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
