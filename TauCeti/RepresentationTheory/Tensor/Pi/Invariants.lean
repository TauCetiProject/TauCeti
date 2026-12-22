/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Tensor.Pi.External

/-!
# Invariants of external tensor products

For a finite family of representations `ρ i` of groups `G i` on vector spaces `V i`, the invariants
of `∏ i, G i` in the external tensor product `⨂ i, V i` are the tensor product of the invariants of
the factors (`Representation.invariants_piExternalTensor`). The vector spaces may be
infinite-dimensional, and nothing is assumed about the groups or the characteristic.

The proof contracts an invariant tensor with linear functionals in all slots but one. The result is
an invariant vector of the remaining factor, so the tensor is not changed by applying in that slot
a linear projection of `V i` onto its invariants.

## Main results

* `PiTensorProduct.eq_of_forall_dualDistrib_eq`: over a field, tensors are separated by products of
  linear functionals.
* `Representation.invariants_piExternalTensor`: the invariants of an external tensor product.
* `Representation.piTensorProductInvariantsEquiv`: the same as a linear equivalence.
-/

public section

noncomputable section

open scoped TensorProduct

variable {ι : Type*} [Finite ι] {k : Type*} [Field k] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module k (V i)]

namespace PiTensorProduct

/-- Over a field, two elements of a finite tensor product are equal if all products of linear
functionals of the factors agree on them. -/
theorem eq_of_forall_dualDistrib_eq {x y : ⨂[k] i, V i}
    (h : ∀ φ : ∀ i, Module.Dual k (V i),
      dualDistrib (tprod k φ) x = dualDistrib (tprod k φ) y) : x = y := by
  have := Fintype.ofFinite ι
  let b (i : ι) := Module.Basis.ofVectorSpace k (V i)
  refine (Basis.piTensorProduct b).ext_elem fun p ↦ ?_
  have key : (Basis.piTensorProduct b).coord p = dualDistrib (tprod k fun i ↦ (b i).coord (p i)) :=
    PiTensorProduct.ext <| MultilinearMap.ext fun v ↦ by
      simp [Basis.piTensorProduct_repr_tprod_apply]
  simpa only [← key, Module.Basis.coord_apply] using h fun i ↦ (b i).coord (p i)

/-- Contracting all slots of `x` but the slot `i` with functionals gives a vector of `V i`,
compatibly with endomorphisms of `V i`. -/
private theorem exists_slice [DecidableEq ι] (x : ⨂[k] i, V i) (φ : ∀ i, Module.Dual k (V i))
    (i : ι) : ∃ v : V i, ∀ (f : Module.End k (V i)) (ψ : Module.Dual k (V i)),
      dualDistrib (tprod k (Function.update φ i ψ))
        (PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i f) x) = ψ (f v) := by
  have := Fintype.ofFinite ι
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    refine ⟨(r * ∏ j ∈ Finset.univ.erase i, φ j (u j)) • u i, fun f ψ ↦ ?_⟩
    rw [map_smul, map_smul, map_tprod, dualDistrib_apply,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
          Function.update_of_ne (Finset.ne_of_mem_erase hj), LinearMap.id_apply]]
    simp only [Function.update_self, map_smul, smul_eq_mul]
    ring
  | add x y hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨v', hv'⟩ := hy
    exact ⟨v + v', fun f ψ ↦ by simp only [map_add, hv, hv']⟩

/-- A tensor fixed by a group acting in the slot `i` is fixed by every endomorphism of `V i` that is
the identity on the invariants. -/
private theorem map_update_eq_self [DecidableEq ι] {x : ⨂[k] i, V i} {i : ι} {G : Type*} [Group G]
    (ρ : Representation k G (V i))
    (hx : ∀ g, PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i (ρ g)) x = x)
    {p : Module.End k (V i)} (hp : ∀ v ∈ ρ.invariants, p v = v) :
    PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i p) x = x := by
  refine eq_of_forall_dualDistrib_eq fun φ ↦ ?_
  obtain ⟨v, hv⟩ := exists_slice x φ i
  have hid (ψ : Module.Dual k (V i)) :
      dualDistrib (tprod k (Function.update φ i ψ)) x = ψ v := by
    simpa [Function.update_eq_self_iff.2, PiTensorProduct.map_id] using hv LinearMap.id ψ
  have hvinv : v ∈ ρ.invariants := fun g ↦
    sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ ↦ by
      rw [map_sub, ← hv, hx, hid, sub_self]
  have := hv p (φ i)
  rw [hp v hvinv, ← hid, Function.update_eq_self] at this
  exact this

end PiTensorProduct

namespace Representation

open PiTensorProduct

variable {G : ι → Type*} [∀ i, Group (G i)] (ρ : ∀ i, Representation k (G i) (V i))

/-- **The invariants of an external tensor product** of a finite family of representations over a
field are the tensor product of the invariants of the factors. -/
theorem invariants_piExternalTensor : (piExternalTensor ρ).invariants =
    LinearMap.range (PiTensorProduct.map fun i ↦ (ρ i).invariants.subtype) := by
  classical
  have := Fintype.ofFinite ι
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · choose q hq using fun i ↦ (ρ i).invariants.subtype.exists_leftInverse_of_injective
      (ρ i).invariants.ker_subtype
    let p (i : ι) : Module.End k (V i) := (ρ i).invariants.subtype ∘ₗ q i
    have hp (i : ι) (v : V i) (hv : v ∈ (ρ i).invariants) : p i v = v :=
      congrArg Subtype.val (LinearMap.congr_fun (hq i) ⟨v, hv⟩)
    -- Applying the projections `p i` in the slots of `s` does not change `x`.
    have key (s : Finset ι) :
        PiTensorProduct.map (fun i ↦ if i ∈ s then p i else LinearMap.id) x = x := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        have hslot : PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i (p i)) x = x :=
          map_update_eq_self (ρ i) (fun g ↦ by
            have := hx (Pi.mulSingle i g)
            rw [piExternalTensor_apply] at this
            convert this using 3
            funext j
            obtain rfl | hj := eq_or_ne j i
            · simp
            · rw [Function.update_of_ne hj, Pi.mulSingle_eq_of_ne hj, map_one]
              rfl) (hp i)
        conv_rhs => rw [← hslot, ← ih, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
        congr 2
        funext j
        obtain rfl | hj := eq_or_ne j i
        · simp [hi]
        · simp [hj]
    refine ⟨PiTensorProduct.map q x, ?_⟩
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    simpa using key Finset.univ
  · rintro _ ⟨y, rfl⟩ g
    rw [piExternalTensor_apply, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    congr 2
    funext i
    ext v
    exact v.property (g i)

/-- **The invariants of an external tensor product**, as a linear equivalence from the tensor
product of the invariants of the factors. -/
def piTensorProductInvariantsEquiv :
    (⨂[k] i, (ρ i).invariants) ≃ₗ[k] (piExternalTensor ρ).invariants :=
  (LinearEquiv.ofInjective (PiTensorProduct.map fun i ↦ (ρ i).invariants.subtype) (by
    choose q hq using fun i ↦ (ρ i).invariants.subtype.exists_leftInverse_of_injective
      (ρ i).invariants.ker_subtype
    refine Function.LeftInverse.injective (g := PiTensorProduct.map q) fun x ↦ ?_
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    simp [hq])).trans (LinearEquiv.ofEq _ _ (invariants_piExternalTensor ρ).symm)

/-- The equivalence is the tensor product of the inclusions of the invariants. -/
@[simp]
theorem coe_piTensorProductInvariantsEquiv (x : ⨂[k] i, (ρ i).invariants) :
    (piTensorProductInvariantsEquiv ρ x : ⨂[k] i, V i) =
      PiTensorProduct.map (fun i ↦ (ρ i).invariants.subtype) x :=
  (rfl)

end Representation
