/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.LocalHomeomorph
public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Slice
import TauCeti.RepresentationTheory.Continuous.Intertwining

/-!
# The normal directions of a coordinate change of an implicit atlas

Let `𝒜` be an implicit atlas of virtual dimension `d`, let `I ⊆ J` be finite sets of indices, and
let `x` be a point of the zero set `Z_IJ = s_(J ∖ I)⁻¹(0) ⊆ X_J` of the extra obstruction
`s_(J ∖ I) : X_J → E_(J ∖ I) = ∏_(α ∈ J ∖ I) E_α`, lying over the regular locus of `X_I`. The
coordinate change at `x` compares the local orientation line `Hₙ(X_J, X_J ∖ {x}; ℤ)`,
`n = d + dim E_J`, with that of `X_I` at `ψ_IJ x`, and it has two factors: the footprint map
`ψ_IJ : Z_IJ → X_I` relates the line of `Z_IJ` at `x` to that of `X_I`, and the normal directions
`E_(J ∖ I)` relate the line of `X_J` to that of `Z_IJ`. This file treats the second factor, for the
action of the stabilizer of `x`, and combines it with the first, which is in
`TauCeti.Topology.ImplicitAtlas.LocalHomeomorph`.

Over the regular locus, `s_(J ∖ I)` is locally a product projection
(`TauCeti.ImplicitAtlas.exists_openPartialHomeomorph`), so `Z_IJ` is a slice of `X_J` cut out by
the normal coordinate `s_(J ∖ I)`, and `Γ_J` transforms that coordinate linearly, through its
representation on `E_(J ∖ I)` (`TauCeti.ImplicitAtlas.Core.kuranishiSdiff_act`). Hence an
element `g` of `Γ_J` fixing `x` acts on the local orientation line of `X_J` at `x` as it acts on
that of `Z_IJ`, times the sign of the determinant of its action on `E_(J ∖ I)`
(`TauCeti.ImplicitAtlas.localHomologyMap_act_eq_sign_det_mul_smul`, from
`TauCeti.localHomologyMap_uliftInt_eq_sign_det_mul_smul_of_slice`).

Since the determinant of the action on `E_J = E_I × E_(J ∖ I)` is the product of the determinants
on the two factors, the condition of local orientability passes from the slice to `X_J`: if `g`
acts on the line of `Z_IJ` at `x` by the sign of the determinant of its restriction to `Γ_I` on
`E_I`, then it acts on the line of `X_J` at `x` by the sign of its determinant on `E_J`
(`TauCeti.ImplicitAtlas.localHomologyMap_act_eq_sign_det_smul_of_kuranishiZeroSet`). In
orientation lines: the stabilizer acts on `o_x(X_J) ⊗ o(E_J)^∨` as on `o_x(Z_IJ) ⊗ o(E_I)^∨`. This
is the normal-direction ingredient of the compatibility, with coordinate changes, of the
identifications `ψ_∅I^* o_X ≅ o_(X_I^reg) ⊗ o(E_I)^∨` used to build the virtual orientation sheaf
`o_X`; neither `o_X` nor those identifications are constructed here. The isomorphism of lines along
the coordinate change is `TauCeti.ImplicitAtlas.localHomologyCoordinateChangeIso`. In this file,
the action of `g` on `Z_IJ` is any continuous self-map `k` of `Z_IJ` agreeing with `g`.

Over the regular locus of `X_I` the footprint map is a local homeomorphism, equivariant for `Γ_J`
acting on `Z_IJ` and on `X_I` through the restriction `Γ_J → Γ_I`, so `g` acts on the line of
`Z_IJ` at `x` as its restriction acts on the line of `X_I` at `ψ_IJ x`
(`TauCeti.ImplicitAtlas.Core.localHomologyMap_zeroSetAct_eq_zsmul_id_iff`). Together, the
condition of local orientability passes along the coordinate change: if the restriction of `g` to
`Γ_I` acts on the line of `X_I` at `ψ_IJ x` by the sign of its determinant on `E_I`, then `g` acts
on the line of `X_J` at `x` by the sign of its determinant on `E_J`
(`TauCeti.ImplicitAtlas.localHomologyMap_act_eq_sign_det_smul_of_footprintMap`).

The thickenings are taken in `Type`, as in `TauCeti.localHomologyMap_uliftInt_slice_eq_smul`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1 (implicit
  atlases), Definitions 4.1.2 and 4.1.3 (local orientability and the virtual orientation sheaf).
-/

public section

open CategoryTheory Set Module

namespace TauCeti.ImplicitAtlas

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ}

/-- **The extra obstruction is equivariant.** An element `g ∈ Γ_J` transforms the extra obstruction
`s_(J ∖ I) : X_J → E_(J ∖ I)` by its action on `E_(J ∖ I)`, through the restriction of `g` to
`Γ_(J ∖ I)`: each component `s_α`, `α ∈ J ∖ I`, is transformed by `ρ_α (g α)`. -/
theorem Core.kuranishiSdiff_act (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) (I : Finset A)
    {J : Finset A} (g : (α : J) → Γ α) (y : T J) :
    kuranishiSdiff 𝒜.kuranishi I J (act J g y) =
      Representation.externalPi (fun α : ↥(J \ I) ↦ ρ α)
        (Finset.restrict₂ (π := Γ) Finset.sdiff_subset g) (kuranishiSdiff 𝒜.kuranishi I J y) := by
  funext α
  rw [kuranishiSdiff_apply, 𝒜.kuranishi_act, Representation.externalPi_apply, kuranishiSdiff_apply,
    Finset.restrict₂]

/-- **The normal factor of a coordinate change.** Let `I ⊆ J`, let `x` be a point of the zero set
`Z_IJ` of the extra obstruction `s_(J ∖ I)` whose footprint `ψ_IJ x` is regular, and let `g` in
`Γ_J` fix `x`, acting on `Z_IJ` by `k`. If `k` acts on the local orientation line
`Hₘ(Z_IJ, Z_IJ ∖ {x}; ℤ)`, `m = d + dim E_I`, as multiplication by `ε`, then `g` acts on the local
orientation line `Hₙ(X_J, X_J ∖ {x}; ℤ)`, `n = d + dim E_J`, as multiplication by `ε` times the
sign of the determinant of its action on `E_(J ∖ I)`. -/
theorem localHomologyMap_act_eq_sign_det_mul_smul (𝒜 : ImplicitAtlas Γ E ρ T act X d)
    {I J : Finset A} (hIJ : I ⊆ J) (x : kuranishiZeroSet 𝒜.kuranishi I J)
    (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I) {g : (α : J) → Γ α} (hg : act J g x = x)
    {k : C(kuranishiZeroSet 𝒜.kuranishi I J, kuranishiZeroSet 𝒜.kuranishi I J)}
    (hk : ∀ y, (k y : T J) = act J g y) (hk' : k ⁻¹' {x} ⊆ {x}) {m n : ℕ}
    (hm : (m : ℤ) = d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ))
    (hn : (n : ℤ) = d + ∑ α ∈ J, (finrank ℝ (E α) : ℤ)) {ε : ℤ}
    (hε : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) k hk' m = ε • 𝟙 _) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (act J g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n =
      ((SignType.sign (LinearMap.det (Representation.externalPi (fun α : ↥(J \ I) ↦ ρ α)
        (Finset.restrict₂ (π := Γ) Finset.sdiff_subset g))) : ℤ) * ε) • 𝟙 _ := by
  -- The product chart, with the normal coordinate `s_(J ∖ I)` placed first and read in a
  -- Euclidean space `V` through a linear equivalence `φ : E_(J ∖ I) ≃ V`.
  obtain ⟨m', hm', e, hxe, he⟩ := 𝒜.exists_openPartialHomeomorph hIJ x hx
  obtain rfl : m = m' := by omega
  set r := finrank ℝ ((α : ↥(J \ I)) → E α)
  let φ : ((α : ↥(J \ I)) → E α) ≃L[ℝ] EuclideanSpace ℝ (Fin r) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let e' := e.transHomeomorph ((Homeomorph.prodComm _ _).trans
    (φ.toHomeomorph.prodCongr (Homeomorph.refl _)))
  have he' : ∀ y ∈ e'.source, (e' y).1 = φ (kuranishiSdiff 𝒜.kuranishi I J y) := fun y hy ↦ by
    simpa [e'] using congrArg φ (he y hy)
  have hC : ∀ y ∈ e'.source, y ∈ kuranishiZeroSet 𝒜.kuranishi I J ↔ (e' y).1 = 0 :=
    fun y hy ↦ by rw [he' y hy, φ.map_eq_zero_iff, kuranishiSdiff_eq_zero_iff]
  have hxe' : (x : T J) ∈ e'.source := by simpa [e'] using hxe
  -- `g` acts on `E_(J ∖ I)` by `ρ' g'`, hence on `V` by the conjugate `L = φ ∘ ρ' g' ∘ φ⁻¹`, which
  -- transforms the normal coordinate and has the same determinant.
  set g' := Finset.restrict₂ (π := Γ) Finset.sdiff_subset g
  set ρ' := Representation.externalPi (fun α : ↥(J \ I) ↦ ρ α)
  let Lₑ : EuclideanSpace ℝ (Fin r) ≃L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (φ.symm.trans (ρ'.toContinuousLinearEquiv g')).trans φ
  let L : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) := Lₑ
  have hL : Function.Injective L := Lₑ.injective
  have hdet : L.det = LinearMap.det (ρ' g') := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_conj (ρ' g') φ.toLinearEquiv]
    exact congrArg _ (LinearMap.ext fun v ↦ by simp [L, Lₑ])
  have hν : ∀ y ∈ e'.source, act J g y ∈ e'.source → (e' (act J g y)).1 = L (e' y).1 :=
    fun y hy hgy ↦ by
      rw [he' y hy, he' _ hgy, 𝒜.kuranishiSdiff_act]
      simp only [L, Lₑ, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.symm_apply_apply, Representation.toContinuousLinearEquiv_apply,
        ρ', g']
  -- Degrees: `n = dim E_(J ∖ I) + m`.
  have hdim : r + m = n := by
    have hsum := Finset.sum_sdiff hIJ (f := fun α ↦ (finrank ℝ (E α) : ℤ))
    have hr : (r : ℤ) = ∑ α ∈ J \ I, (finrank ℝ (E α) : ℤ) := by
      simp only [r, Module.finrank_pi_fintype, Nat.cast_sum]
      exact Finset.sum_coe_sort (J \ I) fun α ↦ (finrank ℝ (E α) : ℤ)
    omega
  rw [← hdim, ← hdet]
  exact localHomologyMap_uliftInt_eq_sign_det_mul_smul_of_slice e' hC x.property hxe' hg
    (Homeomorph.preimage_singleton_subset_of_apply_eq hg) hL hν hk hk' finrank_euclideanSpace_fin hε

/-- **Local orientability passes from the slice along the normal directions.** Let `I ⊆ J`, let
`x` be a point of the zero set `Z_IJ` whose footprint `ψ_IJ x` is regular, and let `g` in `Γ_J` fix
`x`, acting on `Z_IJ` by `k`. If `k` acts on the local orientation line
`Hₘ(Z_IJ, Z_IJ ∖ {x}; ℤ)`, `m = d + dim E_I`, by the sign of the determinant of the action of the
restriction of `g` to `Γ_I` on `E_I`, then `g` acts on the local orientation line
`Hₙ(X_J, X_J ∖ {x}; ℤ)`, `n = d + dim E_J`, by the sign of the determinant of its action on `E_J`,
as local orientability (`TauCeti.ImplicitAtlas.IsLocallyOrientable`) asks of it. -/
theorem localHomologyMap_act_eq_sign_det_smul_of_kuranishiZeroSet
    (𝒜 : ImplicitAtlas Γ E ρ T act X d) {I J : Finset A} (hIJ : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I)
    {g : (α : J) → Γ α} (hg : act J g x = x)
    {k : C(kuranishiZeroSet 𝒜.kuranishi I J, kuranishiZeroSet 𝒜.kuranishi I J)}
    (hk : ∀ y, (k y : T J) = act J g y) (hk' : k ⁻¹' {x} ⊆ {x}) {m n : ℕ}
    (hm : (m : ℤ) = d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ))
    (hn : (n : ℤ) = d + ∑ α ∈ J, (finrank ℝ (E α) : ℤ))
    (hε : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) k hk' m =
      (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α)
        (Finset.restrict₂ (π := Γ) hIJ g))) : ℤ) • 𝟙 _) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (act J g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n =
      (SignType.sign (LinearMap.det (Representation.externalPi (fun α : J ↦ ρ α) g)) : ℤ) •
        𝟙 _ := by
  -- The determinant on `E_J` is the product of those on `E_(J ∖ I)` and `E_I`.
  rw [𝒜.localHomologyMap_act_eq_sign_det_mul_smul hIJ x hx hg hk hk' hm hn hε,
    ← Representation.det_externalPi_sdiff_mul ρ hIJ g, sign_mul, SignType.coe_mul]

/-- **Local orientability passes along a coordinate change.** Let `I ⊆ J`, let `x` be a point of
the zero set `Z_IJ` whose footprint `ψ_IJ x` is regular, and let `g` in `Γ_J` fix `x`, so that its
restriction `g|_I` to `Γ_I` fixes `ψ_IJ x`. If `g|_I` acts on the local orientation line
`Hₘ(X_I, X_I ∖ {ψ_IJ x}; ℤ)`, `m = d + dim E_I`, by the sign of the determinant of its action on
`E_I`, then `g` acts on the local orientation line `Hₙ(X_J, X_J ∖ {x}; ℤ)`, `n = d + dim E_J`, by
the sign of the determinant of its action on `E_J`. -/
theorem localHomologyMap_act_eq_sign_det_smul_of_footprintMap
    (𝒜 : ImplicitAtlas Γ E ρ T act X d) {I J : Finset A} (hIJ : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I)
    {g : (α : J) → Γ α} (hg : act J g x = x) {m n : ℕ}
    (hm : (m : ℤ) = d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ))
    (hn : (n : ℤ) = d + ∑ α ∈ J, (finrank ℝ (E α) : ℤ))
    (hε : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (act I (Finset.restrict₂ (π := Γ) hIJ g)).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq
          (𝒜.act_footprintMap_eq hIJ hg)) m =
      (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α)
        (Finset.restrict₂ (π := Γ) hIJ g))) : ℤ) • 𝟙 _) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (act J g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n =
      (SignType.sign (LinearMap.det (Representation.externalPi (fun α : J ↦ ρ α) g)) : ℤ) •
        𝟙 _ :=
  -- The footprint factor moves the hypothesis from `X_I` to `Z_IJ`, where `g` acts through
  -- `zeroSetAct`; the normal factor then moves it to `X_J`.
  have hgx : 𝒜.zeroSetAct I g x = x := Subtype.ext ((𝒜.coe_zeroSetAct_apply I g x).trans hg)
  𝒜.localHomologyMap_act_eq_sign_det_smul_of_kuranishiZeroSet hIJ x hx hg
    (k := (𝒜.zeroSetAct I g).toContinuousMap) (𝒜.coe_zeroSetAct_apply I g)
    (Homeomorph.preimage_singleton_subset_of_apply_eq hgx) hm hn
    ((𝒜.localHomologyMap_zeroSetAct_eq_zsmul_id_iff _ hIJ g hgx hx m _).2 hε)

end TauCeti.ImplicitAtlas
