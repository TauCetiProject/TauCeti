/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FreeLoop
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# Homotopy groups of contractible free loops

If the homotopy group of the target vanishes in a positive degree, the split
free-loop sequence identifies the homotopy group of contractible loops with
the homotopy group of the target in the next degree.

## References

* Morgan and Tian, *Ricci Flow and the Poincaré Conjecture*, Section 18.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

namespace TauCeti

variable {Q : Type*} [TopologicalSpace Q]

private theorem bijective_contractibleLoopHomotopyGroupHom (n : ℕ) (x : Q)
    (h : Subsingleton (HomotopyGroup (Fin (n + 1)) Q x)) :
    Function.Bijective (contractibleLoopHomotopyGroupHom x n) := by
  refine ⟨injective_contractibleLoopHomotopyGroupHom x n, fun a ↦ ?_⟩
  have ha : a ∈ (HomotopyGroup.mapHom (N := Fin (n + 1)) basepointContractibleLoop
      (basepointContractibleLoop_constContractibleLoop x)).ker := by
    rw [MonoidHom.mem_ker]
    exact h.elim _ _
  rwa [← range_contractibleLoopHomotopyGroupHom] at ha

/-- When the target homotopy group in degree `n + 1` vanishes, the shifted injection identifies
the homotopy group of the target in degree `n + 2` with that of contractible free loops in degree
`n + 1`. -/
def homotopyGroupMulEquivContractibleLoops (n : ℕ) (x : Q)
    (h : Subsingleton (HomotopyGroup (Fin (n + 1)) Q x)) :
    HomotopyGroup (Fin (n + 2)) Q x ≃*
      HomotopyGroup (Fin (n + 1)) (contractibleLoops Q) (constContractibleLoop x) :=
  MulEquiv.ofBijective (contractibleLoopHomotopyGroupHom x n)
    (bijective_contractibleLoopHomotopyGroupHom n x h)

/-- The isomorphism from the shifted group is the native injection obtained by forgetting
the based-loop condition. -/
@[simp]
theorem homotopyGroupMulEquivContractibleLoops_apply (n : ℕ) (x : Q)
    (h : Subsingleton (HomotopyGroup (Fin (n + 1)) Q x))
    (a : HomotopyGroup (Fin (n + 2)) Q x) :
    homotopyGroupMulEquivContractibleLoops n x h a = contractibleLoopHomotopyGroupHom x n a := by
  rw [homotopyGroupMulEquivContractibleLoops, MulEquiv.ofBijective_apply]

/-- A simply connected space with trivial second homotopy group has simply connected
contractible free-loop space. -/
theorem simplyConnectedSpace_contractibleLoops [SimplyConnectedSpace Q] (x : Q)
    (h₂ : Subsingleton (HomotopyGroup (Fin 2) Q x)) :
    SimplyConnectedSpace (contractibleLoops Q) := by
  have h₁ := subsingleton_homotopyGroup_of_lt_two x (k := 1) (by decide)
  have hc := (homotopyGroupMulEquivContractibleLoops 0 x h₁).toEquiv.subsingleton_congr.mp h₂
  let : Subsingleton (FundamentalGroup (contractibleLoops Q) (constContractibleLoop x)) :=
    (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).subsingleton_congr.mp hc
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup (constContractibleLoop x)

end TauCeti
