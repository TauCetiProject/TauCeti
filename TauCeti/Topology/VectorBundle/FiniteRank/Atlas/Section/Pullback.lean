/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.Basic
import TauCeti.Logic.Function.Basic
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Complement

/-!
# Sections of a pulled-back variable-rank bundle

Let `f : X → Y` be a continuous map and `A` a variable-rank vector bundle over `Y`, given by a
bundle atlas. A continuous section `s` of `A` pulls back to the section `x ↦ s (f x)` of `f* A`
(`TauCeti.FiniteRankAtlas.Section.pullback`), semilinearly along the ring homomorphism
`C(Y, 𝕜) → C(X, 𝕜)` given by precomposition with `f`. Extending scalars gives the comparison map

`C(X, 𝕜) ⊗ Γ(Y, A) → Γ(X, f* A)`, `c ⊗ s ↦ c • (s ∘ f)`,

natural in `A` (`TauCeti.FiniteRankAtlas.Section.baseChange_map`). Pulling back along the two ways
round a commutative square gives the same section
(`TauCeti.FiniteRankAtlas.Section.map_pullbackFunctorCompIsoOfCommSq_hom_app`).

The comparison map is an isomorphism when `A` is trivial of constant rank, since both sides are free
on the constant coordinate sections, and so also when `A` is a direct summand of such a bundle
(`TauCeti.FiniteRankAtlas.Section.baseChange_bijective_of_retract`). When `Y` is compact and normal
and the scalars are real or complex, every bundle is a direct summand of a trivial one, so the
comparison map is an isomorphism for every `A`
(`TauCeti.FiniteRankAtlas.Section.baseChangeEquiv`). No condition is imposed on `X`.

The extension of scalars is `TauCeti.BalancedExtension`, which takes the ring homomorphism as an
argument instead of an algebra structure. For a bundle with a fixed model fibre the pullback of
sections is `TauCeti.ContinuousSection.pullback`.

## Main definitions

* `TauCeti.FiniteRankAtlas.Section.pullback`: pullback of sections, as a semilinear map.
* `TauCeti.FiniteRankAtlas.Section.baseChange`: the comparison map from the extension of scalars.
* `TauCeti.FiniteRankAtlas.Section.baseChangeEquiv`: the comparison isomorphism over a compact
  normal space.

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

/-- Pulling a section back along the two ways round a commutative square gives the same section,
under the identification `pullbackFunctorCompIsoOfCommSq` of the two pullbacks of the bundle. -/
@[simp]
theorem map_pullbackFunctorCompIsoOfCommSq_hom_app {S T : Type*} [TopologicalSpace S]
    [TopologicalSpace T] {m : C(S, X)} {g : C(S, Y)} {i : C(X, T)} {j : C(Y, T)}
    (h : i.comp m = j.comp g) {B : FiniteRankAtlas 𝕜 T} (s : B.Section) :
    map (A := (B.pullback i).pullback m) (D := (B.pullback j).pullback g)
        ((pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app B) (pullback m (pullback i s)) =
      pullback g (pullback j s) := by
  refine ext fun x ↦ (map_apply _ _ x).trans ?_
  rw [pullback_apply, pullback_apply, pullback_apply, pullback_apply]
  -- The fibre of `(B.pullback j).pullback g` over `x` is literally that of `B` over `j (g x)`, so
  -- the two vectors can be compared in the total space of `B`.
  refine (TotalSpace.mk_inj (E := B.Fiber)).1 <|
    (mk_fiberMap_pullbackFunctorCompIsoOfCommSq_hom_app h B x (s (i (m x)))).trans ?_
  exact congrArg (fun y ↦ (⟨y, s y⟩ : TotalSpace Unit B.Fiber)) (DFunLike.congr_fun h x)

/-- Let `a : f* A ⟶ E` and `b : f* D ⟶ E'` be maps out of pulled-back bundles that intertwine the
pullback of `g : A ⟶ D` with `c : E ⟶ E'`. Then `b` sends the pullback of `g s` to the image under
`c` of `a` applied to the pullback of `s`, for every section `s` of `A`. -/
theorem map_pullback_map_eq {E E' : FiniteRankAtlas 𝕜 X} {g : A ⟶ D} {a : A.pullback f ⟶ E}
    {b : D.pullback f ⟶ E'} {c : E ⟶ E'} (h : pullbackMap f g ≫ b = a ≫ c) (s : A.Section) :
    map b (pullback f (map g s)) = map c (map a (pullback f s)) := by
  rw [← map_pullback, map_map_of_comp_eq_comp h]

variable (A) in
/-- The comparison map `C(X, 𝕜) ⊗ Γ(Y, A) → Γ(X, f* A)`, `c ⊗ s ↦ c • (s ∘ f)`, from the extension
of scalars of the sections of `A` to the sections of its pullback. -/
def baseChange : BalancedExtension (ContinuousMap.compRightAlgHom 𝕜 𝕜 f : C(Y, 𝕜) →+* C(X, 𝕜))
    A.Section →ₗ[C(X, 𝕜)] (A.pullback f).Section :=
  BalancedExtension.lift (pullback f)

@[simp] theorem baseChange_tmul (c : C(X, 𝕜)) (s : A.Section) :
    baseChange A f (BalancedExtension.tmul _ c s) = c • pullback f s :=
  BalancedExtension.lift_tmul _ c s

/-- The comparison map sends `1 ⊗ s` to the pullback `s ∘ f`. Not `@[simp]`: `simp` first rewrites
the left-hand side by `baseChange_tmul`. -/
theorem baseChange_one_tmul (s : A.Section) :
    baseChange A f (BalancedExtension.tmul _ 1 s) = pullback f s :=
  (baseChange_tmul f 1 s).trans (one_smul C(X, 𝕜) (pullback f s))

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

/-- The comparison map of a bundle which is a retract of a trivial bundle of constant rank is
bijective. No condition is imposed on the spaces. -/
theorem baseChange_bijective_of_retract {n : ℕ} (r : Retract A (trivial 𝕜 Y (.const Y n))) :
    Function.Bijective (baseChange A f) := by
  have hr : map r.r ∘ₗ map r.i = LinearMap.id := by rw [← map_comp, r.retract, map_id]
  exact Function.bijective_of_retract
    (a := BalancedExtension.map _ (map r.i)) (c := BalancedExtension.map _ (map r.r))
    (b := map (pullbackMap f r.i)) (d := map (pullbackMap f r.r))
    (baseChange_trivial_bijective f n) (baseChange_map f r.i) (baseChange_map f r.r)
    (BalancedExtension.map_map_of_comp_eq_id hr) fun t ↦ by
      rw [← LinearMap.comp_apply, ← map_comp, ← pullbackMap_comp, r.retract, pullbackMap_id,
        map_id, LinearMap.id_apply]

end Pullback

section Compact

variable [RCLike 𝕜] [CompactSpace Y] [NormalSpace Y] (A : FiniteRankAtlas 𝕜 Y) (f : C(X, Y))

/-- **Sections of a pulled-back bundle.** For a continuous map `f : X → Y` to a compact normal space
and a real or complex bundle `A` over `Y`, the comparison map
`C(X, 𝕜) ⊗ Γ(Y, A) → Γ(X, f* A)`, `c ⊗ s ↦ c • (s ∘ f)`, is bijective. -/
theorem baseChange_bijective : Function.Bijective (baseChange A f) :=
  have ⟨_, ⟨r⟩⟩ := A.exists_retract_trivial
  baseChange_bijective_of_retract f r

/-- The sections of the pullback of a bundle `A` over a compact normal space along `f : X → Y` are
the extension of scalars of the sections of `A` along `C(Y, 𝕜) → C(X, 𝕜)`. -/
noncomputable def baseChangeEquiv :
    BalancedExtension (ContinuousMap.compRightAlgHom 𝕜 𝕜 f : C(Y, 𝕜) →+* C(X, 𝕜)) A.Section
      ≃ₗ[C(X, 𝕜)] (A.pullback f).Section :=
  .ofBijective (baseChange A f) (baseChange_bijective A f)

@[simp] theorem baseChangeEquiv_apply (z : BalancedExtension _ A.Section) :
    baseChangeEquiv A f z = baseChange A f z := (rfl)

@[simp] theorem coe_baseChangeEquiv : (baseChangeEquiv A f).toLinearMap = baseChange A f :=
  LinearMap.ext (baseChangeEquiv_apply A f)

@[simp] theorem baseChangeEquiv_symm_pullback (s : A.Section) :
    (baseChangeEquiv A f).symm (pullback f s) = BalancedExtension.tmul _ 1 s := by
  rw [LinearEquiv.symm_apply_eq, baseChangeEquiv_apply, baseChange_one_tmul]

end Compact

end Section
end TauCeti.FiniteRankAtlas
