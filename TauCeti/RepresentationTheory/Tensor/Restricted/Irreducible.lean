/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Tensor.Restricted
import TauCeti.LinearAlgebra.PiTensorProduct.Slot.Basic
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap
import TauCeti.RepresentationTheory.Tensor.Pi.External

/-!
# Irreducibility and factors of restricted tensor products

Let `ρ i` be irreducible representations of groups `G i` on vector spaces `W i` over a field `k`,
with references `w i` that are fixed by the subgroups `K i` and nonzero for almost all `i`. If the
intertwining endomorphisms of the `ρ i` are scalars, then the representation of the restricted
product `Πʳ i, [G i, K i]` on the restricted tensor product is irreducible
(`Representation.isIrreducible_restrictedTensor`). By Schur's lemma this applies to irreducible
admissible representations over an algebraically closed field, if each `G i` is a topological group
with a compact open subgroup (`Representation.isIrreducible_restrictedTensor_of_isAdmissible`).
Nothing else is needed about the spaces of `K i`-fixed vectors. That they are one-dimensional for
almost all `i` is used, for open `K i`, to show that the restricted tensor product is admissible
(`Representation.isAdmissible_restrictedTensor`).

A nonzero restricted tensor product determines its irreducible factors up to equivalence
(`Representation.Equiv.nonempty_equiv_of_restrictedTensor`), over any field. If the `K i`-fixed
vectors of the factors are the lines spanned by the references for almost all `i`, then the
references are determined up to scalars at almost all places
(`Representation.eventually_exists_smul_ref_eq`), and two restricted tensor products of irreducible
representations are equivalent exactly when their factors are
(`Representation.nonempty_equiv_restrictedTensor_iff`).

## The argument

The finite stages exhaust the restricted tensor product, and the elements of the restricted product
which are `1` outside `S` act on the stage `S` through the external tensor product of the `ρ i` for
`i ∈ S`. That is irreducible, so a nonzero subrepresentation contains every stage that it meets
nontrivially, hence all large stages. For the uniqueness, a nonzero map from an irreducible
representation of `G j` to the restricted tensor product which commutes with `G j` has image in a
single finite stage, and contracting the other slots there gives a nonzero intertwining map to the
factor at `j`.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), §2.
-/

public section

noncomputable section

open Filter Function TauCeti TauCeti.RestrictedTensor
open scoped RestrictedProduct TensorProduct

namespace Representation

variable {ι : Type*} [DecidableEq ι] {k : Type*} [Field k]
  {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {ρ : ∀ i, Representation k (G i) (W i)} {w : ∀ i, W i}
  (hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i)

variable (ρ w) in
/-- The inclusion of a stage `S` containing `j`, as an intertwining map for the actions of the
factor `G j` on the external tensor product of the factors in `S` and on the restricted tensor
product. -/
private def stageInclusion {S : Finset ι} (j : S) :
    IntertwiningMap
      ((piExternalTensor fun i : S ↦ ρ i).comp (MonoidHom.mulSingle (fun i : S ↦ G i) j))
      ((restrictedTensor ρ w hw).comp (RestrictedProduct.mulSingleMonoidHom K (j : ι))) :=
  (ofFinite k W w S).intertwiningMap_of_isIntertwiningMap _ _ fun g y ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.mulSingle_apply,
      RestrictedProduct.mulSingleMonoidHom_apply, restrictedTensor_mulSingle_ofFinite,
      piExternalTensor_mulSingle]

private theorem stageInclusion_apply {S : Finset ι} (j : S) (y : ⨂[k] i : S, W i) :
    stageInclusion ρ w hw j y = ofFinite k W w S y :=
  rfl

section Irreducible

/-- The part of a subrepresentation of a restricted tensor product in the stage `S`, as a
subrepresentation of the external tensor product of the factors in `S`. -/
private def stageSubrepresentation (N : Subrepresentation (restrictedTensor ρ w hw))
    (S : Finset ι) : Subrepresentation (piExternalTensor fun i : S ↦ ρ i) where
  toSubmodule := N.toSubmodule.comap (ofFinite k W w S)
  apply_mem_toSubmodule g y hy := by
    -- It suffices to act in one slot at a time.
    rw [piExternalTensor_apply]
    refine TauCeti.PiTensorProduct.mapsTo_map_of_mapsTo_map_update
      (P := (N.toSubmodule.comap (ofFinite k W w S) : Set (⨂[k] i : S, W i)))
      (fun j y hy ↦ ?_) hy
    have := N.apply_mem_toSubmodule (RestrictedProduct.mulSingle K (j : ι) (g j))
      (Submodule.mem_comap.1 hy)
    rwa [restrictedTensor_mulSingle_ofFinite] at this

private theorem mem_stageSubrepresentation {N : Subrepresentation (restrictedTensor ρ w hw)}
    {S : Finset ι} {y : ⨂[k] i : S, W i} :
    y ∈ (stageSubrepresentation hw N S).toSubmodule ↔ ofFinite k W w S y ∈ N.toSubmodule :=
  Submodule.mem_comap

/-- **Restricted tensor products of irreducible representations are irreducible.** Let the `ρ i` be
irreducible representations over a field, of any dimension, whose intertwining endomorphisms are
scalars, with at most one exception. If almost all references are nonzero, then the restricted
tensor product is irreducible. -/
theorem isIrreducible_restrictedTensor (hρ : ∀ i, (ρ i).IsIrreducible)
    (hEnd : {i | ¬ Surjective (algebraMap k (IntertwiningMap (ρ i) (ρ i)))}.Subsingleton)
    (hw0 : ∀ᶠ i in cofinite, w i ≠ 0) : (restrictedTensor ρ w hw).IsIrreducible := by
  have (i : ι) : Nontrivial (W i) := (hρ i).nontrivial
  have : Nontrivial (RestrictedTensor k W w) :=
    nontrivial_iff.2 (by simpa using eventually_cofinite.1 hw0)
  refine ⟨fun N ↦ (eq_or_ne N ⊥).imp_right fun hN ↦ ?_⟩
  obtain ⟨z, hzN, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun h : N.toSubmodule = ⊥ ↦
    hN (Subrepresentation.toSubmodule_injective (h.trans Subrepresentation.toSubmodule_bot.symm))
  refine Subrepresentation.toSubmodule_injective ?_
  rw [Subrepresentation.toSubmodule_top, eq_top_iff]
  rintro u -
  -- Compare the nonzero element `z` of `N` with an arbitrary `u` at a common stage.
  obtain ⟨S, x, rfl⟩ := exists_ofFinite z
  obtain ⟨T, y, rfl⟩ := exists_ofFinite u
  rw [← ofFinite_stageMap (Finset.subset_union_left (s₂ := T))] at hzN hz
  rw [← ofFinite_stageMap (Finset.subset_union_right (s₁ := S))]
  have : (piExternalTensor fun i : ↥(S ∪ T) ↦ ρ i).IsIrreducible :=
    isIrreducible_piExternalTensor_of_algebraMap_intertwiningMap_surjective _ (fun i ↦ hρ i)
      fun i hi j hj ↦ Subtype.ext (hEnd hi hj)
  have htop : stageSubrepresentation hw N (S ∪ T) = ⊤ :=
    (eq_bot_or_eq_top _).resolve_left fun h ↦ hz <| by
      have : stageMap k w Finset.subset_union_left x ∈
        (stageSubrepresentation hw N (S ∪ T)).toSubmodule :=
        (mem_stageSubrepresentation hw).2 hzN
      rw [h, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at this
      rw [this, map_zero]
  rw [← mem_stageSubrepresentation hw, htop, Subrepresentation.toSubmodule_top]
  exact Submodule.mem_top

/-- **Restricted tensor products of irreducible admissible representations are irreducible**, over
an algebraically closed field, if almost all references are nonzero. Each group is assumed to have
a compact open subgroup. -/
theorem isIrreducible_restrictedTensor_of_isAdmissible [IsAlgClosed k]
    [∀ i, TopologicalSpace (G i)] [∀ i, SeparatelyContinuousMul (G i)]
    (hG : ∀ i, ∃ U : OpenSubgroup (G i), IsCompact (U : Set (G i)))
    [∀ i, IsAdmissible (ρ i)] (hρ : ∀ i, (ρ i).IsIrreducible) (hw0 : ∀ᶠ i in cofinite, w i ≠ 0) :
    (restrictedTensor ρ w hw).IsIrreducible :=
  isIrreducible_restrictedTensor hw hρ (fun i hi ↦ absurd
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible (hG i)).surjective hi) hw0

end Irreducible

section Factors

variable {W' : ι → Type*} [∀ i, AddCommGroup (W' i)] [∀ i, Module k (W' i)]
  {σ : ∀ i, Representation k (G i) (W' i)} {w' : ∀ i, W' i}
  {hw' : ∀ᶠ i in cofinite, ∀ g ∈ K i, σ i g (w' i) = w' i}

/-- **The irreducible constituents of one factor.** An irreducible representation of `G j` which
maps nontrivially to the restriction of a restricted tensor product to `G j` is equivalent to the
factor `σ j`, if that is irreducible. -/
theorem IsIrreducible.nonempty_equiv_of_restrictedTensor_comp_mulSingle {U : Type*}
    [AddCommGroup U] [Module k U] {j : ι} {τ : Representation k (G j) U} [τ.IsIrreducible]
    [(σ j).IsIrreducible] {T : IntertwiningMap τ
      ((restrictedTensor σ w' hw').comp (RestrictedProduct.mulSingleMonoidHom K j))} (hT : T ≠ 0) :
    Nonempty (τ.Equiv (σ j)) := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hT
  replace hu : T u ≠ 0 := by simpa using hu
  have h0 : {i | w' i = 0}.Finite := Set.not_infinite.1 fun h0 ↦
    have := subsingleton_of_infinite_setOf_ref_eq_zero (R := k) h0
    hu (Subsingleton.elim _ _)
  -- A stage `S` which contains `T u`, the index `j` and the places where the reference vanishes.
  obtain ⟨S₀, y₀, hy₀⟩ := exists_ofFinite (T u)
  let S := S₀ ∪ insert j h0.toFinset
  have hjS : j ∈ S := by simp [S]
  let F := stageInclusion σ w' hw' (⟨j, hjS⟩ : S)
  have hF (y : ⨂[k] i : S, W' i) : F y = ofFinite k W' w' S y := stageInclusion_apply hw' _ y
  have hinj : Injective F := fun x y hxy ↦
    ofFinite_injective (v := w') S (fun i hi h ↦ hi (by simp [S, h])) (by rwa [hF, hF] at hxy)
  -- As `τ` is irreducible, `T` takes all its values in that stage.
  let N : Subrepresentation τ :=
    { toSubmodule := F.range.toSubmodule.comap T.toLinearMap
      apply_mem_toSubmodule g v hv := by
        have := F.range.apply_mem_toSubmodule g (Submodule.mem_comap.1 hv)
        rwa [IntertwiningMap.toLinearMap_apply, ← T.isIntertwining] at this }
  have hmem {v : U} : v ∈ N.toSubmodule ↔ T v ∈ F.range.toSubmodule := Submodule.mem_comap
  have hN : N = ⊤ := (eq_bot_or_eq_top N).resolve_left fun h ↦ hu <| by
    have : u ∈ N.toSubmodule := hmem.2
      ⟨stageMap k w' Finset.subset_union_left y₀, by
        rw [IntertwiningMap.toLinearMap_apply, hF, ofFinite_stageMap, hy₀]⟩
    rw [h, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at this
    rw [this, map_zero]
  have hrange (v : U) : T v ∈ F.range.toSubmodule :=
    hmem.1 (by simp [hN])
  let T' := (F.equivOfRange hinj (P := F.range) rfl).symm.toIntertwiningMap.comp
    (T.codRestrict F.range hrange)
  have hT' (v : U) : F (T' v) = T v := by
    rw [← F.equivOfRange_apply_coe hinj (P := F.range) rfl]
    simp [T']
  refine IsIrreducible.nonempty_equiv_of_piExternalTensor_comp_mulSingle
    (σ := fun i : S ↦ σ i) (j := ⟨j, hjS⟩) (T := T') fun h ↦ hu ?_
  rw [← hT', h, IntertwiningMap.coe_zero, Pi.zero_apply, map_zero]

variable {hw}

/-- **The factors of a restricted tensor product are unique.** If two restricted tensor products
over a field are nonzero and equivalent, then their factors at `j` are equivalent if they are
irreducible. The references of the two may be unrelated, and nothing is assumed about the other
factors. -/
theorem Equiv.nonempty_equiv_of_restrictedTensor [Nontrivial (RestrictedTensor k W w)]
    (e : (Representation.restrictedTensor ρ w hw).Equiv (Representation.restrictedTensor σ w' hw'))
    (j : ι) [(ρ j).IsIrreducible] [(σ j).IsIrreducible] : Nonempty ((ρ j).Equiv (σ j)) := by
  -- A stage `S` which contains `j` and has nonzero image, and a pure tensor `v` witnessing this.
  obtain ⟨z, hz⟩ := exists_ne (0 : RestrictedTensor k W w)
  obtain ⟨S₀, x₀, rfl⟩ := exists_ofFinite z
  obtain ⟨S, hjS, hS⟩ : ∃ (S : Finset ι) (_ : j ∈ S), ofFinite k W w S ≠ 0 :=
    ⟨insert j S₀, Finset.mem_insert_self j S₀, fun h ↦ hz <| by
      rw [← ofFinite_stageMap (Finset.subset_insert j S₀), h, LinearMap.zero_apply]⟩
  obtain ⟨v, hv⟩ : ∃ v, ofFinite k W w S (PiTensorProduct.tprod k v) ≠ 0 := by
    by_contra! h
    exact hS (PiTensorProduct.ext (MultilinearMap.ext h))
  let T := (stageInclusion ρ w hw (⟨j, hjS⟩ : S)).comp
    (piExternalTensorSlot (fun i : S ↦ ρ i) v ⟨j, hjS⟩)
  refine IsIrreducible.nonempty_equiv_of_restrictedTensor_comp_mulSingle (hw' := hw')
    (T := (e.toIntertwiningMap.res (RestrictedProduct.mulSingleMonoidHom K j)).comp T) fun h ↦
      hv ?_
  have := DFunLike.congr_fun h (v ⟨j, hjS⟩)
  rw [← stageInclusion_apply hw ⟨j, hjS⟩]
  simpa [T] using this

omit [DecidableEq ι] in
/-- **The reference line is unique at almost all places.** If for almost all `i` the reference
`w' i` spans the space of `K i`-fixed vectors of `σ i`, and `w i` is nonzero, then for almost all
`i` every equivalence of `ρ i` with `σ i` sends `w i` to a nonzero multiple of `w' i`. -/
theorem eventually_exists_smul_ref_eq (hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i)
    (hw0 : ∀ᶠ i in cofinite, w i ≠ 0)
    (hline : ∀ᶠ i in cofinite, invariants ((σ i).comp (K i).subtype) = k ∙ w' i) :
    ∀ᶠ i in cofinite, ∀ e : (ρ i).Equiv (σ i), ∃ c : kˣ, e (w i) = c • w' i := by
  filter_upwards [hw, hw0, hline] with i hi hi0 hli e
  have hmem : e (w i) ∈ invariants ((σ i).comp (K i).subtype) := by
    rw [← e.res_apply (K i).subtype, Equiv.apply_mem_invariants_iff]
    exact fun g ↦ hi g g.property
  rw [hli] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hi0 (e.toLinearEquiv.map_eq_zero_iff.1 hc.symm)
  exact ⟨Units.mk0 c hc0, hc.symm⟩

/-- **Restricted tensor products of irreducible representations are equivalent exactly when their
factors are**, if almost all references are nonzero and, for almost all `i`, the reference `w' i`
spans the space of `K i`-fixed vectors of `σ i`. -/
theorem nonempty_equiv_restrictedTensor_iff [∀ i, (ρ i).IsIrreducible]
    [∀ i, (σ i).IsIrreducible] (hw0 : ∀ᶠ i in cofinite, w i ≠ 0)
    (hline : ∀ᶠ i in cofinite, invariants ((σ i).comp (K i).subtype) = k ∙ w' i) :
    Nonempty ((restrictedTensor ρ w hw).Equiv (restrictedTensor σ w' hw')) ↔
      ∀ i, Nonempty ((ρ i).Equiv (σ i)) := by
  have (i : ι) : Nontrivial (W i) := IsIrreducible.nontrivial (ρ := ρ i) inferInstance
  have : Nontrivial (RestrictedTensor k W w) :=
    nontrivial_iff.2 (by simpa using eventually_cofinite.1 hw0)
  refine ⟨fun ⟨e⟩ i ↦ e.nonempty_equiv_of_restrictedTensor i, fun h ↦ ?_⟩
  -- Rescale the equivalences of the factors so that they match the references when they can.
  have (i : ι) : ∃ e : (ρ i).Equiv (σ i),
      (∀ e' : (ρ i).Equiv (σ i), ∃ c : kˣ, e' (w i) = c • w' i) → e (w i) = w' i := by
    obtain ⟨e⟩ := h i
    by_cases hc : ∃ c : kˣ, e (w i) = c • w' i
    · obtain ⟨c, hc⟩ := hc
      refine ⟨.mk (e.toLinearEquiv.trans (LinearEquiv.smulOfUnit c⁻¹)) fun g ↦ ?_, fun _ ↦ ?_⟩
      · ext v
        have := e.toIntertwiningMap.isIntertwining _ _ g v
        simp_all [LinearEquiv.smulOfUnit]
      · simp [hc, LinearEquiv.smulOfUnit]
    · exact ⟨e, fun h ↦ absurd (h e) hc⟩
  choose e he using this
  exact ⟨.restrictedTensor hw hw' e <| eventually_cofinite.1 <|
    (eventually_exists_smul_ref_eq hw hw0 hline).mono he⟩

end Factors

end Representation
