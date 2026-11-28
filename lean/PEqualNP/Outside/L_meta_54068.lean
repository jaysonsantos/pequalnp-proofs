import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54068

open PEqualNP.CircuitLowerBounds

/-- A 10-gate circuit found by SAT-based exact synthesis: inputs 0..5 are the points;
gate `k` writes wire `6 + k`, the output is the last gate. -/
def witness : Circuit :=
  ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [8, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_54068

theorem PEqualNP.Outside.L_meta_54068 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4295485 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_54068.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_54068.witness]
