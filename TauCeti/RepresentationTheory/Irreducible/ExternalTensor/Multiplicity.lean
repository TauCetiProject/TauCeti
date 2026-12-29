/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Tensor.External
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.Density

/-!
# Splitting an irreducible factor off a representation of a product

Let `τ` be a representation of a product of monoids `G × H` over a field `k` and let `ρ` be a
representation of `G`. The intertwining maps from `ρ` to the restriction of `τ` to `G` form the
*multiplicity space* `Hom_G(ρ, τ)`, on which `H` acts by postcomposition
(`Representation.multiplicityRep`), and evaluation `v ⊗ f ↦ f v` is an intertwining map
`ρ ⊠ Hom_G(ρ, τ) → τ` (`Representation.multiplicityEval`).

If `τ` and `ρ` are irreducible, the only endomorphisms of `ρ` are the scalars, and `ρ` occurs in
the restriction of `τ` to `G`, then evaluation is an equivalence and `Hom_G(ρ, τ)` is an irreducible
representation of `H`. So `τ` is the external tensor product of `ρ` with its multiplicity space.

No dimension is assumed to be finite. This is what separates these results from
`Representation.exists_isIrreducible_nonempty_equiv_externalTensor`, where a finite-dimensional
`τ` automatically contains an irreducible `ρ`. An infinite-dimensional `τ` need not contain one, and
the hypothesis that `ρ` occurs has to be supplied by some finiteness property of `τ`, such as
admissibility. The finite-dimensional argument uses that `k[G]` maps onto `End V`; here this is
replaced by the Jacobson density theorem.

## Main definitions

* `Representation.multiplicityRep`: the representation of `H` on `Hom_G(ρ, τ)`.
* `Representation.multiplicityEval`: the evaluation map `ρ ⊠ Hom_G(ρ, τ) → τ`.
* `Representation.multiplicityEquiv`: evaluation as an equivalence, for `τ` and `ρ` irreducible.

## Main results

* `Representation.isIrreducible_externalTensor_of_algebraMap_intertwiningMap_surjective`: an
  external tensor product of irreducible representations is irreducible when the endomorphisms of
  the first factor are scalars.
* `Representation.IsIrreducible.of_externalTensor_left`,
  `Representation.IsIrreducible.of_externalTensor_right`: the factors of an irreducible external
  tensor product are irreducible.
* `Representation.multiplicityEval_injective`: evaluation is injective for irreducible `ρ` with
  scalar endomorphisms, whatever `τ` is.
* `Representation.isIrreducible_multiplicityRep`: the multiplicity space is irreducible.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), 179–183.
-/

public section

open scoped TensorProduct

namespace Representation

variable {k G H V W U : Type*} [Field k] [Monoid G] [Monoid H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

/-! ### Density in the first factor -/

section Density

/-- Given a tensor `z ∈ V ⊗ W`, there are finitely many vectors of `V` such that endomorphisms of
`V` agreeing on them agree on `z` when acting through the first factor. -/
private theorem exists_finset_rTensor_apply_eq (z : V ⊗[k] W) :
    ∃ s : Finset V, ∀ f g : V →ₗ[k] V, (∀ v ∈ s, f v = g v) →
      f.rTensor W z = g.rTensor W z := by
  classical
  induction z using TensorProduct.inductionOn with
  | tmul v w => exact ⟨{v}, fun f g h ↦ by simp [h v (Finset.mem_singleton_self v)]⟩
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun f g h ↦ ?_⟩
    rw [map_add, map_add, hs f g fun v hv ↦ h v (Finset.mem_union_left t hv),
      ht f g fun v hv ↦ h v (Finset.mem_union_right s hv)]

variable {ρ : Representation k G V}

/-- A subspace of `V ⊗ W` stable under an irreducible representation of `G` on `V` with scalar
endomorphisms is stable under every endomorphism of `V`. -/
private theorem IsIrreducible.rTensor_mem (hρ : ρ.IsIrreducible)
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ))) {P : Submodule k (V ⊗[k] W)}
    (hP : ∀ g, ∀ z ∈ P, (ρ g).rTensor W z ∈ P) (f : V →ₗ[k] V) {z : V ⊗[k] W} (hz : z ∈ P) :
    f.rTensor W z ∈ P := by
  obtain ⟨s, hs⟩ := exists_finset_rTensor_apply_eq z
  obtain ⟨a, ha⟩ := hρ.exists_forall_mem_asAlgebraHom_apply_eq hEnd f s
  rw [← hs _ _ ha]
  clear ha
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, LinearMap.rTensor_add, LinearMap.add_apply]
    exact P.add_mem ha hb
  | single g c =>
    rw [asAlgebraHom_single, LinearMap.rTensor_smul, LinearMap.smul_apply]
    exact P.smul_mem c (hP g z hz)

/-- A nonzero subspace of `V ⊗ W` stable under an irreducible representation of `G` on `V` with
scalar endomorphisms contains `v ⊗ w` for one `w ≠ 0` and every `v`. -/
private theorem IsIrreducible.exists_ne_zero_forall_tmul_mem (hρ : ρ.IsIrreducible)
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ))) {P : Submodule k (V ⊗[k] W)}
    (hP : ∀ g, ∀ z ∈ P, (ρ g).rTensor W z ∈ P) (hP0 : P ≠ ⊥) :
    ∃ w : W, w ≠ 0 ∧ ∀ v : V, v ⊗ₜ[k] w ∈ P := by
  obtain ⟨z, hzP, hz⟩ := P.ne_bot_iff.1 hP0
  -- Some linear functional `f` on `V` contracts `z` to a nonzero vector of `W`.
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k V, _root_.TensorProduct.lid k W (f.rTensor W z) ≠ 0 := by
    by_contra! h
    refine hz (TauCeti.tensor_eq_zero_of_forall_rTensor_eq_zero
      (fun f : Module.Dual k V ↦ f) (fun v hv ↦ (Module.forall_dual_apply_eq_zero_iff k v).1 hv) z
      fun f ↦ (_root_.TensorProduct.lid k W).injective ?_)
    simpa only [map_zero] using h f
  refine ⟨_, hf, fun v ↦ ?_⟩
  have key (x : V ⊗[k] W) :
      (f.smulRight v).rTensor W x = v ⊗ₜ _root_.TensorProduct.lid k W (f.rTensor W x) := by
    induction x using TensorProduct.inductionOn with
    | tmul x w => simp [TensorProduct.smul_tmul]
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.tmul_add]
  exact key z ▸ hρ.rTensor_mem hEnd hP _ hzP

end Density

/-! ### Irreducibility of external tensor products and of their factors -/

section Irreducible

variable {ρ : Representation k G V} {σ : Representation k H W}

/-- **External tensor products of irreducibles are irreducible**, in any dimension and over any
field, when the endomorphisms of the first factor are scalars. Over an algebraically closed field
the last condition is automatic for finite-dimensional `ρ`
(`Representation.isIrreducible_externalTensor`), and also for irreducible admissible
representations. -/
theorem isIrreducible_externalTensor_of_algebraMap_intertwiningMap_surjective
    (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible)
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ))) :
    (ρ.externalTensor σ).IsIrreducible := by
  have := hρ.nontrivial
  have := hσ.nontrivial
  have : Nontrivial (V ⊗[k] W) :=
    (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right k V).2 ‹_›
  refine ⟨fun N ↦ (eq_or_ne N ⊥).imp_right fun hN ↦ ?_⟩
  obtain ⟨m, hm, hmN⟩ := hρ.exists_ne_zero_forall_tmul_mem hEnd (P := N.toSubmodule)
    (fun g z hz ↦ by
      have h := N.apply_mem_toSubmodule (g, 1) hz
      rwa [externalTensor_apply, map_one, Module.End.one_eq_id, ← LinearMap.rTensor_def] at h)
    (fun h ↦ hN (Subrepresentation.toSubmodule_injective h))
  refine Subrepresentation.toSubmodule_injective (eq_top_iff.2 ?_)
  rw [← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨v, w, rfl⟩
  -- The vectors `w` with `v ⊗ w ∈ N` contain `m ≠ 0` and are stable under `H`.
  let T : IntertwiningMap σ ((ρ.externalTensor σ).comp (MonoidHom.inr G H)) :=
    (TensorProduct.mk k V W v).intertwiningMap_of_isIntertwiningMap _ _ fun h w ↦ by simp
  exact T.apply_mem_of_apply_mem (P := N.res (MonoidHom.inr G H)) hm (hmN v) w

/-- The first factor of an irreducible external tensor product is irreducible. -/
theorem IsIrreducible.of_externalTensor_left (h : (ρ.externalTensor σ).IsIrreducible) :
    ρ.IsIrreducible := by
  have := h.nontrivial
  have : Nontrivial V := not_subsingleton_iff_nontrivial.1 fun _ ↦
    not_subsingleton (V ⊗[k] W) inferInstance
  have : Nontrivial W := not_subsingleton_iff_nontrivial.1 fun _ ↦
    not_subsingleton (V ⊗[k] W) inferInstance
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k W, f w ≠ 0 := by
    by_contra! hf
    exact hw ((Module.forall_dual_apply_eq_zero_iff k w).1 hf)
  refine ⟨fun N ↦ ?_⟩
  -- Contracting `N ⊗ W` along `f` lands in `N`, and it carries `v ⊗ w` to a multiple of `v`.
  let T := N.subtype.externalTensor (IntertwiningMap.id σ)
  have hT {v : V} (hv : v ⊗ₜ[k] w ∈ T.range) : v ∈ N := by
    obtain ⟨x, hx⟩ := hv
    have hc : _root_.TensorProduct.rid k V (f.lTensor V (T x)) =
        N.subtype (_root_.TensorProduct.rid k _ (f.lTensor _ x)) := by
      clear hx
      induction x using TensorProduct.inductionOn with
      | tmul n w => simp [T]
      | add x y hx hy => simp only [map_add, hx, hy]
    have hv : f w • v = N.subtype (_root_.TensorProduct.rid k _ (f.lTensor _ x)) := by
      rw [← hc]
      exact (by simp : f w • v = _root_.TensorProduct.rid k V (f.lTensor V (v ⊗ₜ w))).trans
        (congrArg (fun y ↦ _root_.TensorProduct.rid k V (f.lTensor V y)) hx.symm)
    exact (N.toSubmodule.smul_mem_iff hf).1 (by
      rw [hv, Subrepresentation.coe_subtype]
      exact SetLike.coe_mem _)
  refine (h.eq_bot_or_eq_top T.range).imp (fun hbot ↦ ?_) fun htop ↦ ?_
  · refine eq_bot_iff.2 fun v hv ↦ ?_
    have hvw : v ⊗ₜ[k] w ∈ T.range := ⟨⟨v, hv⟩ ⊗ₜ w, by simp [T]⟩
    rw [hbot] at hvw
    have h0 : v ⊗ₜ[k] w = 0 := hvw
    simpa [hf] using congrArg (fun y ↦ _root_.TensorProduct.rid k V (f.lTensor V y)) h0
  · exact eq_top_iff.2 fun v _ ↦ hT (htop ▸ Submodule.mem_top)

/-- The second factor of an irreducible external tensor product is irreducible. -/
theorem IsIrreducible.of_externalTensor_right (h : (ρ.externalTensor σ).IsIrreducible) :
    σ.IsIrreducible := by
  have : Representation.IsIrreducible
      ((σ.externalTensor ρ).comp (MulEquiv.prodComm (M := G) (N := H)).toMonoidHom) :=
    (σ.externalTensorComm ρ).symm.isIrreducible h
  have h' : (σ.externalTensor ρ).IsIrreducible := .of_comp (MulEquiv.prodComm (N := H)).toMonoidHom
  exact h'.of_externalTensor_left

end Irreducible

/-! ### The multiplicity space -/

section Multiplicity

variable (ρ : Representation k G V) (τ : Representation k (G × H) U)

/-- For a representation `τ` of `G × H`, the operators `τ (1, h)` intertwine the restriction of `τ`
to `G` with itself. -/
private def inrIntertwiningMap (h : H) :
    IntertwiningMap (τ.comp (MonoidHom.inl G H)) (τ.comp (MonoidHom.inl G H)) :=
  (τ (1, h)).intertwiningMap_of_isIntertwiningMap _ _ fun g u ↦ by
    simp [← mul_apply_eq_comp, ← map_mul]

/-- **The multiplicity space of `ρ` in `τ`** as a representation: `H` acts on the intertwining maps
from `ρ` to the restriction of `τ` to `G` by postcomposition with `τ (1, h)`. -/
def multiplicityRep : Representation k H (IntertwiningMap ρ (τ.comp (MonoidHom.inl G H))) where
  toFun h := IntertwiningMap.llcomp ρ _ _ (inrIntertwiningMap τ h)
  map_one' := LinearMap.ext fun f ↦ DFunLike.ext _ _ fun v ↦
    LinearMap.congr_fun (map_one τ) (f v)
  map_mul' h h' := LinearMap.ext fun f ↦ DFunLike.ext _ _ fun v ↦ by
    have : τ (1, h * h') = τ (1, h) * τ (1, h') := by simp [← map_mul]
    exact LinearMap.congr_fun this (f v)

@[simp]
theorem multiplicityRep_apply_apply (h : H) (f : IntertwiningMap ρ (τ.comp (MonoidHom.inl G H)))
    (v : V) : multiplicityRep ρ τ h f v = τ (1, h) (f v) :=
  (rfl)

/-- **Evaluation** `v ⊗ f ↦ f v`, as an intertwining map from the external tensor product of `ρ`
with its multiplicity space in `τ` to `τ`. -/
noncomputable def multiplicityEval :
    IntertwiningMap (ρ.externalTensor (multiplicityRep ρ τ)) τ :=
  (TensorProduct.lift
    { toFun v :=
        { toFun f := f v
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      map_add' _ _ := LinearMap.ext fun f ↦ map_add f _ _
      map_smul' _ _ := LinearMap.ext fun f ↦ map_smul f _ _ }).intertwiningMap_of_isIntertwiningMap
    _ _ fun p x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul v f =>
        have := IntertwiningMap.isIntertwining _ _ f p.1 v
        simp only [externalTensor_apply_tmul, TensorProduct.lift.tmul, LinearMap.coe_mk,
          AddHom.coe_mk, multiplicityRep_apply_apply, this]
        simp [← mul_apply_eq_comp, ← map_mul]
      | add x y hx hy => simp only [map_add, hx, hy]

@[simp]
theorem multiplicityEval_tmul (v : V) (f : IntertwiningMap ρ (τ.comp (MonoidHom.inl G H))) :
    multiplicityEval ρ τ (v ⊗ₜ f) = f v :=
  (rfl)

variable {ρ τ}

/-- **Evaluation is injective** when `ρ` is irreducible with scalar endomorphisms. There is no
hypothesis on `τ`: the image is the part of `τ` that is isotypic of type `ρ` under `G`. -/
theorem multiplicityEval_injective (hρ : ρ.IsIrreducible)
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ))) :
    Function.Injective (multiplicityEval ρ τ) := by
  rw [← IntertwiningMap.coe_toLinearMap, ← LinearMap.ker_eq_bot]
  by_contra hker
  obtain ⟨f, hf, hfv⟩ := hρ.exists_ne_zero_forall_tmul_mem hEnd (fun g z hz ↦ by
    have h := IntertwiningMap.isIntertwining _ _ (multiplicityEval ρ τ) (g, 1) z
    rw [LinearMap.mem_ker, IntertwiningMap.toLinearMap_apply] at hz ⊢
    rwa [hz, map_zero, externalTensor_apply, map_one, Module.End.one_eq_id,
      ← LinearMap.rTensor_def] at h) hker
  exact hf (DFunLike.ext _ _ hfv)

/-- **An irreducible constituent of the restriction to `G` splits off** an irreducible
representation `τ` of `G × H`: if the endomorphisms of the irreducible representation `ρ` of `G` are
scalars and there is a nonzero intertwining map from `ρ` to the restriction of `τ`, then evaluation
is an equivalence of `τ` with the external tensor product of `ρ` and its multiplicity space. -/
noncomputable def multiplicityEquiv (hτ : τ.IsIrreducible) (hρ : ρ.IsIrreducible)
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)))
    {f : IntertwiningMap ρ (τ.comp (MonoidHom.inl G H))} (hf : f ≠ 0) :
    (ρ.externalTensor (multiplicityRep ρ τ)).Equiv τ :=
  (multiplicityEval ρ τ).ofBijective ⟨multiplicityEval_injective hρ hEnd, by
    have := hτ
    refine (IsIrreducible.surjective_or_eq_zero _).resolve_right fun h ↦ hf ?_
    exact DFunLike.ext _ _ fun v ↦ DFunLike.congr_fun h (v ⊗ₜ f)⟩

@[simp]
theorem multiplicityEquiv_tmul (hτ : τ.IsIrreducible) (hρ : ρ.IsIrreducible)
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)))
    {f : IntertwiningMap ρ (τ.comp (MonoidHom.inl G H))} (hf : f ≠ 0) (v : V)
    (f' : IntertwiningMap ρ (τ.comp (MonoidHom.inl G H))) :
    multiplicityEquiv hτ hρ hEnd hf (v ⊗ₜ f') = f' v :=
  (rfl)

/-- **The multiplicity space is irreducible**: for irreducible representations `τ` of `G × H` and
`ρ` of `G`, the latter with scalar endomorphisms and occurring in the restriction of `τ`, the
representation of `H` on `Hom_G(ρ, τ)` is irreducible. -/
theorem isIrreducible_multiplicityRep (hτ : τ.IsIrreducible) (hρ : ρ.IsIrreducible)
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)))
    {f : IntertwiningMap ρ (τ.comp (MonoidHom.inl G H))} (hf : f ≠ 0) :
    (multiplicityRep ρ τ).IsIrreducible :=
  ((multiplicityEquiv hτ hρ hEnd hf).symm.isIrreducible hτ).of_externalTensor_right

end Multiplicity

end Representation
