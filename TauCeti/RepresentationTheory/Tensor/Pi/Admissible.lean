/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Admissible
public import TauCeti.RepresentationTheory.Tensor.Pi.GFinite
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import TauCeti.LinearAlgebra.PiTensorProduct.Dual
import TauCeti.RepresentationTheory.Admissible.Quotient

/-!
# Finite multiplicities of external tensor products

Let `ρ i` be nonzero locally finite representations of monoids `G i` over a field, for `i` in a
finite set. The external tensor product contains every irreducible representation of `∏ i, G i` with
finite multiplicity exactly when each `ρ i` contains every irreducible representation of `G i` with
finite multiplicity. The field need not be algebraically closed and the `ρ i` need not be
semisimple.

If the `G i` are compact groups, this says that a tensor product of nonzero `(𝔤 i, G i)`-modules is
admissible exactly when its factors are. For an automorphic representation it applies to the
factors at the infinite places.

If the factors have finite multiplicities, take a nonzero vector `u` of an irreducible
subrepresentation `U` and evaluate equivariant maps from `U` at `u`. The value determines the map.
By contracting all slots but one, it lies in a tensor product of finite-dimensional spaces, one for
each factor.

## Main statements

* `Representation.HasFiniteMultiplicities.piExternalTensor`: an external tensor product of locally
  finite representations with finite multiplicities has finite multiplicities.
* `Representation.hasFiniteMultiplicities_piExternalTensor_iff`: an external tensor product of
  nonzero locally finite representations has finite multiplicities exactly when its factors do.
-/

public section

open scoped TensorProduct

namespace Representation

variable {ι : Type*} [Finite ι] {k : Type*} [Field k] {G V : ι → Type*} [∀ i, Monoid (G i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {ρ : ∀ i, Representation k (G i) (V i)}

/-- If the external tensor product of the `ρ i` has finite multiplicities, then there is only a
finite-dimensional space of equivariant maps to `ρ j` from a finite-dimensional subrepresentation,
provided that the other factors have nonzero finite-dimensional subrepresentations. -/
private theorem finiteDimensional_intertwiningMap_of_piExternalTensor
    (h : (piExternalTensor ρ).HasFiniteMultiplicities) {j : ι} (S : ∀ i, Subrepresentation (ρ i))
    [∀ i, FiniteDimensional k (S i).toSubmodule] {v : ∀ i, V i} (hv : ∀ i ≠ j, v i ≠ 0)
    (hvS : ∀ i ≠ j, v i ∈ S i) :
    FiniteDimensional k (IntertwiningMap (S j).toRepresentation (ρ j)) := by
  classical
  rw [piExternalTensor_eq_piTensorProduct] at h
  have := h.finiteDimensional_of_finiteDimensional
    (piTensorProduct fun i ↦ (S i).toRepresentation.comp (Pi.evalMonoidHom G i))
  -- Tensoring a map in the slot `j` with the inclusions of the other `S i` embeds `Hom(S j, ρ j)`
  -- in the space of maps between the external tensor products.
  let F (f : IntertwiningMap (S j).toRepresentation (ρ j)) :
      ∀ i, IntertwiningMap (S i).toRepresentation (ρ i) :=
    Function.update (fun i ↦ (S i).subtype) j f
  let T (f : IntertwiningMap (S j).toRepresentation (ρ j)) :=
    IntertwiningMap.piTensorProduct fun i ↦ (F f i).res (Pi.evalMonoidHom G i)
  have hT (f) : (T f).toLinearMap = PiTensorProduct.map
      (Function.update (fun i ↦ (S i).subtype.toLinearMap) j f.toLinearMap) := by
    rw [IntertwiningMap.piTensorProduct_toLinearMap]
    congr 1
    funext i
    rw [IntertwiningMap.toLinearMap_res]
    exact Function.apply_update (fun _ ↦ IntertwiningMap.toLinearMap) (fun i ↦ (S i).subtype) j f i
  let Ψ : IntertwiningMap (S j).toRepresentation (ρ j) →ₗ[k] IntertwiningMap
      (piTensorProduct fun i ↦ (S i).toRepresentation.comp (Pi.evalMonoidHom G i))
      (piTensorProduct fun i ↦ (ρ i).comp (Pi.evalMonoidHom G i)) :=
    { toFun := T
      map_add' f f' := by
        ext1
        rw [IntertwiningMap.add_toLinearMap, hT, hT, hT, IntertwiningMap.add_toLinearMap,
          PiTensorProduct.map_update_add]
      map_smul' c f := by
        ext1
        rw [RingHom.id_apply, IntertwiningMap.toLinearMap_smul, hT, hT,
          IntertwiningMap.toLinearMap_smul, PiTensorProduct.map_update_smul] }
  refine Module.Finite.of_injective Ψ ((injective_iff_map_eq_zero Ψ).2 fun f h0 ↦ ?_)
  ext u
  by_contra hu
  let s : ∀ i, (S i).toSubmodule :=
    Function.update (fun i ↦ if hi : i = j then 0 else ⟨v i, hvS i hi⟩) j u
  have hs (i : ι) : F f i (s i) ≠ 0 := by
    obtain rfl | hi := eq_or_ne i j
    · simpa [F, s] using hu
    · simpa [F, s, hi] using hv i hi
  refine PiTensorProduct.tprod_ne_zero (R := k) hs ?_
  have := DFunLike.congr_fun h0 (PiTensorProduct.tprod k s)
  simpa only [Ψ, T, LinearMap.coe_mk, AddHom.coe_mk, IntertwiningMap.piTensorProduct_apply_tprod,
    IntertwiningMap.coe_res, IntertwiningMap.coe_zero, Pi.zero_apply] using this

/-- An external tensor product of a finite family of locally finite representations with finite
multiplicities has finite multiplicities. The factors may be zero. -/
theorem HasFiniteMultiplicities.piExternalTensor (hf : ∀ i, ∀ v, (ρ i).IsGFinite v)
    (h : ∀ i, (ρ i).HasFiniteMultiplicities) :
    (Representation.piExternalTensor ρ).HasFiniteMultiplicities := by
  classical
  have := Fintype.ofFinite ι
  refine (hasFiniteMultiplicities_iff _).2 fun U hU ↦ ?_
  have := hU.nontrivial
  obtain ⟨u, hu⟩ := exists_ne (0 : U.toSubmodule)
  -- As a representation of `G j`, `U` has a finite-dimensional subrepresentation `S j` which
  -- contains `u`. The values at `u` of the equivariant maps from `S j` to `ρ j` form `P j`.
  choose S hS huS using fun j ↦ (isGFinite_iff_exists_subrepresentation _ _).1
    (((U.isGFinite_toRepresentation_iff u).2 (isGFinite_piExternalTensor hf _)).comp
      (MonoidHom.mulSingle G j))
  let P (j : ι) : Submodule k (V j) := LinearMap.range
    ((IntertwiningMap.toLinearMapl (S j).toRepresentation (ρ j)).flip ⟨u, huS j⟩)
  have (j : ι) : FiniteDimensional k (P j) := by
    have := (h j).finiteDimensional_of_finiteDimensional (W := (S j).toSubmodule)
      (S j).toRepresentation
    exact LinearMap.finiteDimensional_range _
  let e : IntertwiningMap U.toRepresentation (Representation.piExternalTensor ρ) →ₗ[k]
      ⨂[k] i, V i :=
    (IntertwiningMap.toLinearMapl _ _).flip u
  have he : Function.Injective e := (injective_iff_map_eq_zero e).2 fun f hf0 ↦
    (IsIrreducible.injective_or_eq_zero f).resolve_left fun hinj ↦
      hu (hinj (hf0.trans (map_zero f).symm))
  refine Module.Finite.of_injective
    (e.codRestrict (LinearMap.range (PiTensorProduct.map fun j ↦ (P j).subtype)) fun f ↦
      TauCeti.PiTensorProduct.mem_range_map_subtype_iff.2 fun j φ ↦
        ⟨((piExternalTensorContract ρ φ j).comp (f.res (MonoidHom.mulSingle G j))).comp
          (S j).subtype, ?_⟩) fun f g hfg ↦ he congr(($hfg).val)
  simp [e]

/-- **Finite multiplicities of external tensor products.** An external tensor product of a finite
family of nonzero locally finite representations has finite multiplicities exactly when each factor
does. -/
theorem hasFiniteMultiplicities_piExternalTensor_iff (hf : ∀ i, ∀ v, (ρ i).IsGFinite v)
    [∀ i, Nontrivial (V i)] :
    (piExternalTensor ρ).HasFiniteMultiplicities ↔ ∀ i, (ρ i).HasFiniteMultiplicities := by
  classical
  refine ⟨fun h j ↦ (hasFiniteMultiplicities_iff _).2 fun U hU ↦ ?_, .piExternalTensor hf⟩
  choose v hv using fun i ↦ exists_ne (0 : V i)
  choose T hT hvT using fun i ↦ (isGFinite_iff_exists_subrepresentation _ _).1 (hf i (v i))
  have := hU.nontrivial
  obtain ⟨u, hu⟩ := exists_ne (0 : U.toSubmodule)
  have hUfin : FiniteDimensional k U.toSubmodule :=
    hU.finiteDimensional_of_isGFinite ((U.isGFinite_toRepresentation_iff u).2 (hf j u)) hu
  have (i : ι) : FiniteDimensional k (Function.update T j U i).toSubmodule := by
    obtain rfl | hi := eq_or_ne i j
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hi]
      exact hT i
  have := finiteDimensional_intertwiningMap_of_piExternalTensor h (j := j)
    (Function.update T j U) (fun i _ ↦ hv i) fun i hi ↦ by
      rw [Function.update_of_ne hi]
      exact hvT i
  rwa [Function.update_self] at this

end Representation
