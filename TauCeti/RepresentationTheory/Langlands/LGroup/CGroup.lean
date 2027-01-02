/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPushout.Points
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Inclusion
public import TauCeti.RepresentationTheory.Langlands.LGroup.Coefficients.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Algebra.AlgebraicGroup.CharacterValue
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Topology
import TauCeti.Algebra.AlgebraicGroup.Product.Topology
import TauCeti.Algebra.Group.Hom.Powers

/-!
# The C-group

Let `G = Spec H` be a flat affine group over a commutative ring `k` with an action `σ` of a group
`W`, and let `μ₂ → G` be a central homomorphism that is fixed by `W`, with coordinate map `ε`. Put
```text
E = (G × 𝔾ₘ) / μ₂,
```
where `μ₂` is embedded by `ζ ↦ (ζ, ζ⁻¹)`. The group `W` acts on `E` through `G`, and the **C-group**
is the L-group `E(K) ⋊ W` of `E`.

This is the construction of Buzzard and Gee. There `G` is the dual group of a connected reductive
group `𝒢` over a field `F`, `W` is the absolute Galois group of `F`, and `μ₂ → G` is the restriction
to `μ₂` of the cocharacter of the dual torus given by the sum `2ρ` of the positive roots of `𝒢`. In
that case `E` is the dual group of a central extension of `𝒢` by `𝔾ₘ`. Here the homomorphism
`μ₂ → G` is a parameter, so the results hold for every such datum.

The class of `(g, z)` in `E` is sent to `z²` by a homomorphism `d : E → 𝔾ₘ` with kernel `G`. So the
C-group has a homomorphism `d` to `Kˣ`, whose kernel is the L-group of `G`.

## Main definitions

* `TauCeti.Langlands.CGroup`: the C-group.
* `TauCeti.Langlands.CGroup.mk`: the element of the C-group given by `g ∈ G(K)` and `z ∈ Kˣ`.
  It is continuous in `g` and `z` (`TauCeti.Langlands.CGroup.continuous_mk`).
* `TauCeti.Langlands.CGroup.dCoordinate`: the function `[(g, z)] ↦ z²` on `E`, which gives `d`.
* `TauCeti.Langlands.CGroup.d`: the homomorphism from the C-group to `Kˣ`. It is continuous
  (`TauCeti.Langlands.CGroup.continuous_d`).
* `TauCeti.Langlands.CGroup.ofLGroup`: the homomorphism from the L-group to the C-group.
  It is continuous (`TauCeti.Langlands.CGroup.continuous_ofLGroup`).

## Main results

* `TauCeti.Langlands.CGroup.ofLGroup_injective` and `TauCeti.Langlands.CGroup.range_ofLGroup`: the
  L-group is the kernel of `d`.
* `TauCeti.Langlands.CGroup.mk_eq_one_iff`: the class of `(g, z)` is trivial exactly when it comes
  from a square root of unity.
* `TauCeti.Langlands.CGroup.exists_mk_mul_inr_eq_iff`: an element `x` of the C-group is of the form
  `[(g, z)] w` exactly when `d x` is a square.
* `TauCeti.Langlands.CGroup.isTopologicalGroup`: the C-group is a topological group if an open
  subgroup of `W` acts trivially.
* `TauCeti.Langlands.CGroup.mapValue_mk`, `TauCeti.Langlands.CGroup.d_mapValue` and
  `TauCeti.Langlands.CGroup.mapValue_ofLGroup`: the elements `[(g, z)]`, the homomorphism `d` and
  the homomorphism from the L-group are compatible with a change of coefficients.

## References

* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §5.3.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.DiagonalizableGroup
open TauCeti.RootsOfUnityGroup

namespace TauCeti.Langlands

universe u v w

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} [Module.Flat k H]
  {W : Type v} [Group W] {ε : H →ₐc[k] MonoidAlgebra k (Multiplicative (ZMod 2))}

/-- **The C-group** `E(K) ⋊ W`, where `E = (G × 𝔾ₘ) / μ₂`, of an affine group `G = Spec H` with an
action `σ` of `W` and a central homomorphism `μ₂ → G` with coordinate map `ε` that is fixed by
`W`. -/
abbrev CGroup (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom)) (σ : W →* Aut H)
    (hσ : ∀ w, ε.comp (σ w).asIso.hom.hom = ε) (K : Type w) [CommRing K] [Algebra k K] : Type _ :=
  LGroup (CentralPushout.mapAut hε (toMultiplicativeZMod_surjective 2) σ hσ) K

namespace CGroup

variable (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom)) (σ : W →* Aut H)
  (hσ : ∀ w, ε.comp (σ w).asIso.hom.hom = ε) (K : Type w) [CommRing K] [Algebra k K]

/-- **The C-group is a topological group** if an open subgroup of `W` acts trivially on `G`, for
example if the action of `W` factors through a finite quotient of a Galois group. -/
theorem isTopologicalGroup [TopologicalSpace W] [IsTopologicalGroup W]
    (hσ' : IsOpen (σ.ker : Set W)) [TopologicalSpace K] [IsTopologicalSemiring K] :
    IsTopologicalGroup (CGroup hε σ hσ K) :=
  LGroup.isTopologicalGroup (Subgroup.isOpen_mono (CentralPushout.ker_le_ker_mapAut ..) hσ') K

/-! ### The elements `[(g, z)]` -/

/-- The element `[(g, z)]` of the C-group given by `g ∈ G(K)` and `z ∈ Kˣ`. -/
def mk : WithConv (H →ₐ[k] K) × Kˣ →* CGroup hε σ hσ K :=
  inl.comp <| (CentralPushout.mk hε (toMultiplicativeZMod_surjective 2)).comp <|
    (MonoidHom.id _).prodMap (zpowersMulHom Kˣ).toMonoidHom

/-- The element `[(g, z)]` is the class of `(g, χ)` for the character `χ` of `ℤ` with value `z` at
`1`. -/
theorem mk_apply (x : WithConv (H →ₐ[k] K) × Kˣ) :
    mk hε σ hσ K x =
      inl (CentralPushout.mk hε (toMultiplicativeZMod_surjective 2) (x.1, zpowersMulHom Kˣ x.2)) :=
  (rfl)

/-- The element `[(g, z)]` depends continuously on `g` and `z`. -/
theorem continuous_mk [TopologicalSpace K] [IsTopologicalSemiring K] [TopologicalSpace W] :
    Continuous (mk hε σ hσ K) := by
  have hz : Continuous fun x : WithConv (H →ₐ[k] K) × Kˣ ↦
      (DiagonalizableGroup.pointsMulEquiv (R := k)).symm (zpowersMulHom Kˣ x.2) :=
    continuous_iff_pointsMulEquiv.mpr fun n ↦
      (continuous_snd.zpow n.toAdd).congr fun x ↦ by
        rw [MulEquiv.apply_symm_apply, zpowersMulHom_apply, Pi.pow_apply]
  refine (SemidirectProduct.continuous_inl.comp <|
    (BialgHom.continuous_mapDomain
      (CentralPushout.ι hε (toMultiplicativeZMod_surjective 2))).comp <|
      (AffineGroup.Product.pointsContinuousMulEquiv k H _ K).symm.continuous.comp <|
        continuous_fst.prodMk hz).congr fun x ↦ ?_
  simp only [Function.comp_apply, mk_apply, CentralPushout.mk_apply,
    ContinuousMulEquiv.toHomeomorph_eq_ofClass, Homeomorph.coe_ofClass,
    AffineGroup.Product.pointsContinuousMulEquiv_symm_apply,
    AffineGroup.Product.pointsMulEquiv_symm_apply]

/-- The component of `[(g, z)]` in `E(K)` is the class of `(g, z)`. -/
@[simp]
theorem mk_left (x : WithConv (H →ₐ[k] K) × Kˣ) :
    (mk hε σ hσ K x).left =
      CentralPushout.mk hε (toMultiplicativeZMod_surjective 2) (x.1, zpowersMulHom Kˣ x.2) := by
  rw [mk_apply, left_inl]

/-- The element `[(g, z)]` has trivial image in `W`. -/
@[simp]
theorem mk_right (x : WithConv (H →ₐ[k] K) × Kˣ) : (mk hε σ hσ K x).right = 1 := by
  rw [mk_apply, right_inl]

variable {K} in
/-- **The element `[(g, z)]` is trivial exactly when `(g, z)` is the image `(ε(ζ), ζ⁻¹)` of a square
root of unity `ζ`.** -/
theorem mk_eq_one_iff {g : WithConv (H →ₐ[k] K)} {z : Kˣ} :
    mk hε σ hσ K (g, z) = 1 ↔ ∃ ζ : rootsOfUnity 2 K,
      g = BialgHom.mapDomain ε ((RootsOfUnityGroup.pointsMulEquiv 2).symm ζ) ∧
        z = (ζ : Kˣ)⁻¹ := by
  rw [mk_apply, map_eq_one_iff _ inl_injective, CentralPushout.mk_eq_one_iff,
    (characterMulEquivRootsOfUnity (A := K) 2).surjective.exists]
  refine exists_congr fun ξ ↦ ?_
  rw [coe_characterMulEquivRootsOfUnity, pointsMulEquiv_symm_characterMulEquivRootsOfUnity]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ MonoidHom.ext_mint ?_⟩
  · simpa using DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  · simp [h]

/-- The group `W` acts on `[(g, z)]` through `g`. -/
theorem inr_mul_mk_mul_inr_inv (w : W) (x : WithConv (H →ₐ[k] K) × Kˣ) :
    inr w * mk hε σ hσ K x * (inr w)⁻¹ = mk hε σ hσ K (pointsAction σ K w x.1, x.2) := by
  rw [mk_apply, mk_apply, ← map_inv, ← inl_aut, CentralPushout.pointsAction_mapAut_mk]

variable {K} in
/-- A change of coefficients `f` sends `[(g, z)]` to `[(f g, f z)]`. -/
@[simp]
theorem mapValue_mk {K' : Type*} [CommRing K'] [Algebra k K'] (f : K →ₐ[k] K')
    (x : WithConv (H →ₐ[k] K) × Kˣ) :
    LGroup.mapValue _ f (mk hε σ hσ K x) =
      mk hε σ hσ K' (AlgHom.mapValue f x.1, Units.map (f : K →* K') x.2) := by
  rw [mk_apply, mk_apply, LGroup.mapValue_inl, CentralPushout.mapValue_mk,
    MonoidHom.comp_zpowersMulHom]

/-! ### The homomorphism to `Kˣ` -/

/-- The homomorphism `d` from the C-group to `Kˣ`. It is trivial on `W`, and sends `[(g, z)]` to
`z²`. -/
def d : CGroup hε σ hσ K →* Kˣ :=
  SemidirectProduct.lift
    ((MonoidHom.eval (Multiplicative.ofAdd (1 : ℤ))).comp <|
      DiagonalizableGroup.pointsMulEquiv.toMonoidHom.comp <| BialgHom.mapDomain <|
        CentralPushout.toDiagonalizable hε (toMultiplicativeZMod_surjective 2)
          (toMultiplicativeZMod_comp_powMonoidHom 2)) 1 fun w ↦ MonoidHom.ext fun q ↦ by
    simp [-BialgHom.mapDomain_apply]

@[simp]
theorem d_inr (w : W) : d hε σ hσ K (inr w) = 1 := by
  simp [d]

/-- The homomorphism `d` is the homomorphism `(G × 𝔾ₘ) / μ₂ → 𝔾ₘ` on the first component. -/
theorem d_apply (x : CGroup hε σ hσ K) :
    d hε σ hσ K x = DiagonalizableGroup.pointsMulEquiv (BialgHom.mapDomain
      (CentralPushout.toDiagonalizable hε (toMultiplicativeZMod_surjective 2)
        (toMultiplicativeZMod_comp_powMonoidHom 2)) x.left) (Multiplicative.ofAdd (1 : ℤ)) := by
  conv_lhs => rw [← inl_left_mul_inr_right x, map_mul, d_inr, mul_one, d, lift_inl]
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    MonoidHom.eval_apply_apply]

/-- The image in `𝔾ₘ(K)` of the first component of `x`, as a character of `ℤ`, is `n ↦ d(x) ^ n`. -/
theorem pointsMulEquiv_mapDomain_toDiagonalizable_left (x : CGroup hε σ hσ K) :
    DiagonalizableGroup.pointsMulEquiv (BialgHom.mapDomain
      (CentralPushout.toDiagonalizable hε (toMultiplicativeZMod_surjective 2)
        (toMultiplicativeZMod_comp_powMonoidHom 2)) x.left) = zpowersMulHom Kˣ (d hε σ hσ K x) :=
  MonoidHom.ext_mint <| by
    rw [← d_apply]
    simp

/-- The homomorphism `d` is continuous. -/
theorem continuous_d [TopologicalSpace K] [TopologicalSpace W] : Continuous (d hε σ hσ K) :=
  ((DiagonalizableGroup.continuous_pointsMulEquiv_apply (Multiplicative.ofAdd (1 : ℤ))).comp <|
    (BialgHom.continuous_mapDomain _).comp continuous_left).congr fun x ↦ (d_apply hε σ hσ K x).symm

/-- The homomorphism `d` sends `[(g, z)]` to `z²`. -/
@[simp]
theorem d_mk (x : WithConv (H →ₐ[k] K) × Kˣ) : d hε σ hσ K (mk hε σ hσ K x) = x.2 ^ 2 := by
  rw [d_apply, mk_apply, left_inl, CentralPushout.mapDomain_toDiagonalizable_mk,
    MulEquiv.apply_symm_apply]
  simp

variable {K} in
/-- The homomorphism `d` commutes with a change of coefficients. -/
@[simp]
theorem d_mapValue {K' : Type*} [CommRing K'] [Algebra k K'] (f : K →ₐ[k] K')
    (x : CGroup hε σ hσ K) :
    d hε σ hσ K' (LGroup.mapValue _ f x) = Units.map (f : K →* K') (d hε σ hσ K x) := by
  rw [d_apply, d_apply, LGroup.mapValue_left, BialgHom.mapDomain_mapValue_apply,
    DiagonalizableGroup.pointsMulEquiv_mapValue, MonoidHom.comp_apply]
  exact Units.ext (by simp)

variable {K} in
/-- An element `x` of the C-group is of the form `[(g, z)] w` exactly when `d x` is a square. In
particular, every element is of this form if every element of `Kˣ` is a square. -/
theorem exists_mk_mul_inr_eq_iff {x : CGroup hε σ hσ K} :
    (∃ y w, mk hε σ hσ K y * inr w = x) ↔ IsSquare (d hε σ hσ K x) := by
  constructor
  · rintro ⟨y, w, rfl⟩
    exact ⟨y.2, by simp [sq]⟩
  · rintro ⟨r, hr⟩
    have h : DiagonalizableGroup.pointsMulEquiv (BialgHom.mapDomain
        (CentralPushout.toDiagonalizable hε (toMultiplicativeZMod_surjective 2)
          (toMultiplicativeZMod_comp_powMonoidHom 2)) x.left) =
        (zpowersMulHom Kˣ r).comp (powMonoidHom 2) := by
      rw [pointsMulEquiv_mapDomain_toDiagonalizable_left, hr]
      exact MonoidHom.ext_mint (by simp [sq])
    obtain ⟨⟨g, χ⟩, hx⟩ := (CentralPushout.exists_mk_eq_iff _ _ _
      (ker_toMultiplicativeZMod_eq_range 2).le).mpr ⟨_, h⟩
    refine ⟨(g, χ (Multiplicative.ofAdd 1)), x.right, ?_⟩
    have hχ : zpowersMulHom Kˣ (χ (Multiplicative.ofAdd 1)) = χ := MonoidHom.ext_mint (by simp)
    rw [mk_apply, hχ, hx, inl_left_mul_inr_right]

/-! ### The function `[(g, z)] ↦ z²` -/

section DCoordinate

/-- The coordinate ring of `(G × 𝔾ₘ) / μ₂`. -/
local notation "𝒪E" => centralPushout hε (toMultiplicativeZMod_surjective 2)

/-- The coordinate map of the homomorphism `G → (G × 𝔾ₘ) / μ₂`. -/
local notation "ιG" => CentralPushout.inl hε (toMultiplicativeZMod_surjective 2)

/-- The regular function `[(g, z)] ↦ z²` on `(G × 𝔾ₘ) / μ₂`. -/
def dCoordinate : 𝒪E :=
  CentralPushout.toDiagonalizable hε (toMultiplicativeZMod_surjective 2)
    (toMultiplicativeZMod_comp_powMonoidHom 2) (.single (.ofAdd 1) 1)

/-- The function `[(g, z)] ↦ z²` is a character of `(G × 𝔾ₘ) / μ₂`. -/
@[simp]
theorem isGroupLikeElem_dCoordinate : IsGroupLikeElem k (dCoordinate hε) :=
  (MonoidAlgebra.isGroupLikeElem_single_one _).map _

/-- The character `[(g, z)] ↦ z²` of `(G × 𝔾ₘ) / μ₂`, as a group-like element. Its values at points
are given by `GroupLike.characterValue`. -/
def dGroupLike : GroupLike k 𝒪E := ⟨dCoordinate hε, isGroupLikeElem_dCoordinate hε⟩

/-- The function underlying the character `dGroupLike` is `dCoordinate`. -/
@[simp]
theorem val_dGroupLike : (dGroupLike hε : 𝒪E) = dCoordinate hε :=
  (rfl)

variable {A : Type*} [CommRing A] [Algebra k A]

/-- The value of the function `[(g, z)] ↦ z²` at a point of `(G × 𝔾ₘ) / μ₂` is the value at `1` of
the character of `ℤ` given by the image of the point in `𝔾ₘ`. -/
theorem ofConv_dCoordinate (y : WithConv (𝒪E →ₐ[k] A)) :
    y.ofConv (dCoordinate hε) = DiagonalizableGroup.pointsMulEquiv (BialgHom.mapDomain
      (CentralPushout.toDiagonalizable hε (toMultiplicativeZMod_surjective 2)
        (toMultiplicativeZMod_comp_powMonoidHom 2)) y) (.ofAdd 1) := by
  simp [dCoordinate, DiagonalizableGroup.pointsMulEquiv_apply]

/-- The function `[(g, z)] ↦ z²` is multiplicative. -/
@[simp]
theorem mul_ofConv_dCoordinate (y y' : WithConv (𝒪E →ₐ[k] A)) :
    (y * y').ofConv (dCoordinate hε) =
      y.ofConv (dCoordinate hε) * y'.ofConv (dCoordinate hε) := by
  simp only [← val_dGroupLike, ← GroupLike.val_characterValue, map_mul, Units.val_mul]

/-- The value of the function `[(g, z)] ↦ z²` at the unit is `1`. -/
-- Not `@[simp]`: `AlgHom.convOne_apply` and `isGroupLikeElem_dCoordinate` already prove it.
theorem one_ofConv_dCoordinate : (1 : WithConv (𝒪E →ₐ[k] A)).ofConv (dCoordinate hε) = 1 := by
  rw [← val_dGroupLike, ← GroupLike.val_characterValue, map_one, Units.val_one]

/-- The values of the function `[(g, z)] ↦ z²` at `y⁻¹` and at `y` are inverse to each other. -/
theorem inv_ofConv_dCoordinate_mul (y : WithConv (𝒪E →ₐ[k] A)) :
    y⁻¹.ofConv (dCoordinate hε) * y.ofConv (dCoordinate hε) = 1 := by
  rw [← val_dGroupLike, ← GroupLike.val_characterValue, ← GroupLike.val_characterValue, map_inv,
    Units.inv_mul]

/-- The value of the function `[(g, z)] ↦ z²` at the class of `(g, χ)`, where `χ` is the character
`n ↦ z ^ n` of `ℤ`. -/
@[simp]
theorem mk_ofConv_dCoordinate (x : WithConv (H →ₐ[k] A) × (Multiplicative ℤ →* Aˣ)) :
    (CentralPushout.mk hε (toMultiplicativeZMod_surjective 2) x).ofConv (dCoordinate hε) =
      (x.2 (.ofAdd 1) : A) ^ 2 := by
  rw [ofConv_dCoordinate, CentralPushout.mapDomain_toDiagonalizable_mk, MulEquiv.apply_symm_apply]
  simp

/-- The function `[(g, z)] ↦ z²` is `1` on `G`. -/
theorem mapDomain_inl_ofConv_dCoordinate (g : WithConv (H →ₐ[k] A)) :
    (BialgHom.mapDomain ιG g).ofConv (dCoordinate hε) = 1 := by
  rw [CentralPushout.mapDomain_inl, mk_ofConv_dCoordinate]
  simp

/-- A point of `(G × 𝔾ₘ) / μ₂` is a point of `G` exactly when the function `[(g, z)] ↦ z²` is `1`
there. -/
theorem exists_mapDomain_inl_eq_iff {y : WithConv (𝒪E →ₐ[k] A)} :
    (∃ g, BialgHom.mapDomain ιG g = y) ↔ y.ofConv (dCoordinate hε) = 1 := by
  refine ⟨?_, fun h ↦ CentralPushout.exists_mapDomain_inl_eq hε _
    (toMultiplicativeZMod_comp_powMonoidHom 2) (ker_toMultiplicativeZMod_eq_range 2).le ?_⟩
  · rintro ⟨g, rfl⟩
    exact mapDomain_inl_ofConv_dCoordinate hε g
  · rw [← map_eq_one_iff _ (DiagonalizableGroup.pointsMulEquiv (R := k) (A := A)).injective]
    refine MonoidHom.ext_mint (Units.ext ?_)
    rw [← ofConv_dCoordinate, h, _root_.one_apply, Units.val_one]

/-- The value of the function `[(g, z)] ↦ z²` at the first component of an element `x` of the
C-group is `d x`. -/
@[simp]
theorem left_ofConv_dCoordinate (x : CGroup hε σ hσ K) :
    x.left.ofConv (dCoordinate hε) = d hε σ hσ K x := by
  rw [ofConv_dCoordinate, ← d_apply]

variable {hε σ hσ} in
/-- The first component of an element `x` of the C-group lies in the fibre over `q` exactly when
`d x = q`. -/
theorem left_ofConv_dCoordinate_eq_iff {A : Type*} [CommRing A] [Algebra k A] {q : kˣ}
    {x : CGroup hε σ hσ A} : x.left.ofConv (dCoordinate hε) = algebraMap k A q ↔
      d hε σ hσ A x = Units.map (algebraMap k A) q := by
  rw [left_ofConv_dCoordinate, Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass]

end DCoordinate

/-! ### The homomorphism from the L-group -/

/-- The homomorphism from the L-group of `G` to the C-group. -/
def ofLGroup : LGroup σ K →* CGroup hε σ hσ K :=
  LGroup.map (_root_.CommHopfAlgCat.ofHom (CentralPushout.inl hε _)) (.id W) (fun w ↦ by
    ext1
    rw [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp,
      _root_.CommHopfAlgCat.hom_ofHom, CentralPushout.mapAut_apply_asIso_hom_hom,
      CentralPushout.inl_comp_map, MonoidHom.id_apply]) K

/-- On the first component, the homomorphism from the L-group is the homomorphism `G → E`. -/
@[simp]
theorem ofLGroup_left (x : LGroup σ K) :
    (ofLGroup hε σ hσ K x).left = BialgHom.mapDomain
      (CentralPushout.inl hε (toMultiplicativeZMod_surjective 2)) x.left := by
  rw [ofLGroup, LGroup.map_left, _root_.CommHopfAlgCat.hom_ofHom]

/-- The homomorphism from the L-group to the C-group is a homomorphism over `W`. -/
@[simp]
theorem ofLGroup_right (x : LGroup σ K) : (ofLGroup hε σ hσ K x).right = x.right := by
  rw [ofLGroup, LGroup.map_right, MonoidHom.id_apply]

@[simp]
theorem ofLGroup_inl (g : WithConv (H →ₐ[k] K)) :
    ofLGroup hε σ hσ K (inl g) = mk hε σ hσ K (g, 1) := by
  rw [ofLGroup, LGroup.map_inl, _root_.CommHopfAlgCat.hom_ofHom, CentralPushout.mapDomain_inl,
    mk_apply, map_one]

@[simp]
theorem ofLGroup_inr (w : W) : ofLGroup hε σ hσ K (inr w) = inr w := by
  rw [ofLGroup, LGroup.map_inr, MonoidHom.id_apply]

/-- The homomorphism from the L-group to the C-group is injective. -/
theorem ofLGroup_injective : Function.Injective (ofLGroup hε σ hσ K) :=
  LGroup.map_injective _ _ _ _
    (BialgHom.mapDomain_injective_of_surjective _ <| by
      simpa only [_root_.CommHopfAlgCat.hom_ofHom] using CentralPushout.inl_surjective hε _)
    (by simpa only [MonoidHom.coe_id] using Function.injective_id)

/-- The homomorphism from the L-group to the C-group is continuous. -/
theorem continuous_ofLGroup [TopologicalSpace K] [TopologicalSpace W] :
    Continuous (ofLGroup hε σ hσ K) :=
  LGroup.continuous_map _ _ _ K (by simpa only [MonoidHom.coe_id] using continuous_id)

variable {K} in
/-- The homomorphism from the L-group to the C-group commutes with a change of coefficients. -/
theorem mapValue_ofLGroup {K' : Type*} [CommRing K'] [Algebra k K'] (f : K →ₐ[k] K')
    (x : LGroup σ K) :
    LGroup.mapValue _ f (ofLGroup hε σ hσ K x) = ofLGroup hε σ hσ K' (LGroup.mapValue σ f x) := by
  rw [ofLGroup, ofLGroup, LGroup.mapValue_map]

/-- The homomorphism `d` is trivial on the image of the L-group. -/
@[simp]
theorem d_ofLGroup (x : LGroup σ K) : d hε σ hσ K (ofLGroup hε σ hσ K x) = 1 := by
  rw [← inl_left_mul_inr_right x, map_mul, map_mul, ofLGroup_inl, ofLGroup_inr, d_mk, d_inr,
    one_pow, one_mul]

/-- **The L-group is the kernel of the homomorphism `d`** from the C-group to `Kˣ`. -/
theorem range_ofLGroup : (ofLGroup hε σ hσ K).range = (d hε σ hσ K).ker := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨y, rfl⟩
    exact MonoidHom.mem_ker.mpr (d_ofLGroup ..)
  · obtain ⟨g, hg⟩ := CentralPushout.exists_mapDomain_inl_eq (q := x.left) hε
      (toMultiplicativeZMod_surjective 2) (toMultiplicativeZMod_comp_powMonoidHom 2)
      (ker_toMultiplicativeZMod_eq_range 2).le <| by
        rw [← map_eq_one_iff (DiagonalizableGroup.pointsMulEquiv (R := k) (A := K))
          (MulEquiv.injective _), pointsMulEquiv_mapDomain_toDiagonalizable_left,
          MonoidHom.mem_ker.mp hx, map_one]
    refine ⟨inl g * inr x.right, ?_⟩
    rw [map_mul, ofLGroup_inl, ofLGroup_inr, mk_apply, map_one, ← CentralPushout.mapDomain_inl, hg,
      inl_left_mul_inr_right]

end CGroup

end TauCeti.Langlands
