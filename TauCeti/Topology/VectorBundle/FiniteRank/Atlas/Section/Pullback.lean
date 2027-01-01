/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.Topology.Category.TopCat.Pushout
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.Basic
import TauCeti.CategoryTheory.Limits.Types.Pushouts
import TauCeti.Logic.Function.Basic
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Complement

/-!
# Sections of a pulled-back variable-rank bundle

Let `f : X → Y` be a continuous map and `A` a variable-rank vector bundle over `Y`, given by a
bundle atlas. A continuous section `s` of `A` pulls back to the section `x ↦ s (f x)` of `f* A`
(`TauCeti.FiniteRankAtlas.Section.pullback`), semilinearly along the ring homomorphism
`C(Y, 𝕜) → C(X, 𝕜)` given by precomposition with `f`. Extending scalars gives the comparison map

`C(X, 𝕜) ⊗ Γ(Y, A) → Γ(X, f* A)`, `c ⊗ s ↦ c • (s ∘ f)`,

natural in `A` (`TauCeti.FiniteRankAtlas.Section.baseChange_map`). It is an isomorphism when `A` is
trivial of constant rank, since both sides are free on the constant coordinate sections. When `Y` is
compact and normal and the scalars are real or complex, every bundle is a direct summand of a
trivial one, so the comparison map is an isomorphism for every `A`
(`TauCeti.FiniteRankAtlas.Section.baseChangeEquiv`). No condition is imposed on `X`.

The extension of scalars is `TauCeti.BalancedExtension`, which takes the ring homomorphism as an
argument instead of an algebra structure. For a bundle with a fixed model fibre the pullback of
sections is `TauCeti.ContinuousSection.pullback`.

Over a pushout of topological spaces, sections of the pullbacks of a bundle to the two sides that
agree over the attaching space come from a unique section of the bundle.

## Main definitions

* `TauCeti.FiniteRankAtlas.Section.pullback`: pullback of sections, as a semilinear map.
* `TauCeti.FiniteRankAtlas.Section.baseChange`: the comparison map from the extension of scalars.
* `TauCeti.FiniteRankAtlas.Section.baseChangeEquiv`: the comparison isomorphism over a compact
  normal space.

## Main results

* `TauCeti.FiniteRankAtlas.exists_section_pullback_eq_of_isPushout`: sections of a bundle glue
  over a pushout, and `TauCeti.FiniteRankAtlas.Section.ext_of_isPushout`: the glued section is
  unique.

## References

* R. G. Swan, *Vector bundles and projective modules*, Trans. Amer. Math. Soc. 105 (1962), 264–277.
* M. Karoubi, *K-Theory: An Introduction*, Springer (1978), Chapter I, §6.
-/

public section

open Bundle CategoryTheory

namespace TauCeti.FiniteRankAtlas

universe u v w

variable {𝕜 : Type v} {X : Type u} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]

namespace Section

section Pullback

variable [NontriviallyNormedField 𝕜] {A D : FiniteRankAtlas 𝕜 Y} (f : C(X, Y))

/-- **Pullback of continuous sections** along a continuous map `f : X → Y`, semilinear along
precomposition with `f`. -/
def pullback : A.Section →ₛₗ[(ContinuousMap.compRightAlgHom 𝕜 𝕜 f : C(Y, 𝕜) →+* C(X, 𝕜))]
    (A.pullback f).Section where
  toFun s := ⟨fun x ↦ s (f x),
    (A.continuous_mk_pullback_iff f continuous_id _).2 (s.continuous.comp f.continuous)⟩
  -- The fibre of `A.pullback f` over `x` is the fibre `A.Fiber (f x)` with its own operations.
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl

/-- The pullback of `s` along `f` has the value `s (f x)` at `x`. -/
@[simp] theorem pullback_apply (s : A.Section) (x : X) : pullback f s x = s (f x) := (rfl)

/-- Pullback of sections is natural in the bundle. -/
@[simp]
theorem map_pullback (g : A ⟶ D) (s : A.Section) :
    map (pullbackMap f g) (pullback f s) = pullback f (map g s) :=
  ext fun x ↦ by
    rw [map_apply, fiberMap_pullbackMap, pullback_apply, pullback_apply]
    exact (map_apply g s (f x)).symm

variable (A) in
/-- The comparison map `C(X, 𝕜) ⊗ Γ(Y, A) → Γ(X, f* A)`, `c ⊗ s ↦ c • (s ∘ f)`, from the extension
of scalars of the sections of `A` to the sections of its pullback. -/
def baseChange : BalancedExtension (ContinuousMap.compRightAlgHom 𝕜 𝕜 f : C(Y, 𝕜) →+* C(X, 𝕜))
    A.Section →ₗ[C(X, 𝕜)] (A.pullback f).Section :=
  BalancedExtension.lift (pullback f)

@[simp] theorem baseChange_tmul (c : C(X, 𝕜)) (s : A.Section) :
    baseChange A f (BalancedExtension.tmul _ c s) = c • pullback f s :=
  BalancedExtension.lift_tmul _ c s

/-- The comparison map is natural in the bundle. -/
theorem baseChange_map (g : A ⟶ D) (z : BalancedExtension _ A.Section) :
    baseChange D f (BalancedExtension.map _ (map g) z) =
      map (pullbackMap f g) (baseChange A f z) := by
  refine LinearMap.congr_fun (f := baseChange D f ∘ₗ BalancedExtension.map _ (map g))
    (g := map (pullbackMap f g) ∘ₗ baseChange A f) (BalancedExtension.hom_ext fun s ↦ ?_) z
  simp

/-- For a trivial bundle of constant rank the comparison map is an isomorphism over any base: it
carries the basis `1 ⊗ eᵢ` to the constant coordinate sections. -/
theorem baseChange_trivial_bijective (n : ℕ) :
    Function.Bijective (baseChange (trivial 𝕜 Y (.const Y n)) f) := by
  let b := BalancedExtension.basis
    (ContinuousMap.compRightAlgHom 𝕜 𝕜 f : C(Y, 𝕜) →+* C(X, 𝕜)) (trivialConstSectionBasis 𝕜 Y n)
  -- The pullback of the trivial bundle is literally the trivial bundle (`pullback_trivial`).
  let b' : Module.Basis (Fin n) C(X, 𝕜) ((trivial 𝕜 Y (.const Y n)).pullback f).Section :=
    trivialConstSectionBasis 𝕜 X n
  have h : baseChange (trivial 𝕜 Y (.const Y n)) f = (b.equiv b' (.refl _)).toLinearMap :=
    b.ext fun i ↦ by
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, BalancedExtension.basis_apply,
        baseChange_tmul, one_smul]
      exact ext fun x ↦ (trivialConstSectionBasis_apply i (f x)).trans
        (trivialConstSectionBasis_apply i x).symm
  rw [h]
  exact (b.equiv b' (.refl _)).bijective

end Pullback

section Compact

variable [RCLike 𝕜] [CompactSpace Y] [NormalSpace Y] (A : FiniteRankAtlas 𝕜 Y) (f : C(X, Y))

/-- **Sections of a pulled-back bundle.** For a continuous map `f : X → Y` to a compact normal space
and a real or complex bundle `A` over `Y`, the comparison map
`C(X, 𝕜) ⊗ Γ(Y, A) → Γ(X, f* A)`, `c ⊗ s ↦ c • (s ∘ f)`, is bijective. -/
theorem baseChange_bijective : Function.Bijective (baseChange A f) := by
  obtain ⟨n, ⟨r⟩⟩ := A.exists_retract_trivial
  have hr : map r.r ∘ₗ map r.i = LinearMap.id := by rw [← map_comp, r.retract, map_id]
  exact Function.bijective_of_retract
    (a := BalancedExtension.map _ (map r.i)) (c := BalancedExtension.map _ (map r.r))
    (b := map (pullbackMap f r.i)) (d := map (pullbackMap f r.r))
    (baseChange_trivial_bijective f n) (baseChange_map f r.i) (baseChange_map f r.r)
    (BalancedExtension.map_map_of_comp_eq_id hr) fun t ↦ by
      rw [← LinearMap.comp_apply, ← map_comp, ← pullbackMap_comp, r.retract, pullbackMap_id,
        map_id, LinearMap.id_apply]

/-- The sections of the pullback of a bundle `A` over a compact normal space along `f : X → Y` are
the extension of scalars of the sections of `A` along `C(Y, 𝕜) → C(X, 𝕜)`. -/
noncomputable def baseChangeEquiv :
    BalancedExtension (ContinuousMap.compRightAlgHom 𝕜 𝕜 f : C(Y, 𝕜) →+* C(X, 𝕜)) A.Section
      ≃ₗ[C(X, 𝕜)] (A.pullback f).Section :=
  .ofBijective (baseChange A f) (baseChange_bijective A f)

@[simp] theorem baseChangeEquiv_apply (z : BalancedExtension _ A.Section) :
    baseChangeEquiv A f z = baseChange A f z := (rfl)

@[simp] theorem baseChangeEquiv_symm_pullback (s : A.Section) :
    (baseChangeEquiv A f).symm (pullback f s) = BalancedExtension.tmul _ 1 s := by
  rw [LinearEquiv.symm_apply_eq, baseChangeEquiv_apply, baseChange_tmul]
  exact (one_smul C(X, 𝕜) (pullback f s)).symm

end Compact

end Section

section Pushout

variable [NontriviallyNormedField 𝕜] {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B} {i : A ⟶ X}
  {j : B ⟶ X} {D : FiniteRankAtlas 𝕜 X}

/-- **Uniqueness of glued sections.** Two sections of a bundle over a pushout are equal if their
pullbacks to the two sides are equal. -/
theorem Section.ext_of_isPushout (sq : IsPushout m g i j) {σ τ : D.Section}
    (hi : Section.pullback i.hom σ = Section.pullback i.hom τ)
    (hj : Section.pullback j.hom σ = Section.pullback j.hom τ) : σ = τ := by
  refine Section.ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := (TopCat.range_union_range_of_isPushout sq).ge (Set.mem_univ x)
  -- `Section.pullback_apply` is applied by unification: the values of a pulled-back section lie in
  -- the fibres of the pullback, which are those of `D` only by definition.
  · exact (Section.pullback_apply i.hom σ a).symm.trans <|
      congr($hi a).trans (Section.pullback_apply i.hom τ a)
  · exact (Section.pullback_apply j.hom σ b).symm.trans <|
      congr($hj b).trans (Section.pullback_apply j.hom τ b)

/-- **Gluing sections over a pushout.** Sections of the pullbacks of a bundle to the two sides of a
pushout that agree over the attaching space come from a section of the bundle. -/
theorem exists_section_pullback_eq_of_isPushout (sq : IsPushout m g i j)
    (s : (D.pullback i.hom).Section) (t : (D.pullback j.hom).Section)
    (h : ∀ x, (⟨i (m x), s (m x)⟩ : TotalSpace Unit D.Fiber) = ⟨j (g x), t (g x)⟩) :
    ∃ σ : D.Section, Section.pullback i.hom σ = s ∧ Section.pullback j.hom σ = t := by
  -- The fibre of `D.pullback i.hom` at `a` is `D.Fiber (i a)` by definition, and likewise for `j`.
  -- So `s` and `t` are families of vectors in the fibres of `D`, where `hs` and `ht` are equations.
  -- No rewriting is possible, since this identifies types and not terms.
  obtain ⟨σ, hs, ht⟩ := TauCeti.Types.exists_forall_eq_of_isPushout
    ((forget TopCat).map_isPushout sq) (T := D.Fiber) (fun a ↦ s a) (fun b ↦ t b)
    fun x ↦ (TotalSpace.mk.inj (h x)).2
  refine ⟨⟨σ, ?_⟩, Section.ext fun a ↦ (Section.pullback_apply _ _ a).trans (hs a),
    Section.ext fun b ↦ (Section.pullback_apply _ _ b).trans (ht b)⟩
  rw [(TopCat.isQuotientMap_sumElim_of_isPushout sq).continuous_iff, continuous_sum_dom]
  refine ⟨((D.continuous_mk_pullback_iff i.hom continuous_id _).1 s.continuous).congr fun a ↦ ?_,
    ((D.continuous_mk_pullback_iff j.hom continuous_id _).1 t.continuous).congr fun b ↦ ?_⟩
  · exact congrArg (TotalSpace.mk (i a)) (hs a).symm
  · exact congrArg (TotalSpace.mk (j b)) (ht b).symm

end Pushout

end TauCeti.FiniteRankAtlas
