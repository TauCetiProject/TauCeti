/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPushout.Points
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Inclusion
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Topology
import TauCeti.Algebra.AlgebraicGroup.Product.Topology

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
    continuous_iff_continuous_pointsMulEquiv_apply.mpr fun n ↦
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
  have hξ : (characterMulEquivRootsOfUnity 2 ξ : Kˣ) = ξ (generator 2) :=
    Units.ext (characterMulEquivRootsOfUnity_apply 2 ξ)
  have hξ' : (RootsOfUnityGroup.pointsMulEquiv (R := k) (A := K) 2).symm
      (characterMulEquivRootsOfUnity 2 ξ) =
        (DiagonalizableGroup.pointsMulEquiv (R := k) (A := K)).symm ξ := by
    rw [MulEquiv.symm_apply_eq]
    ext
    simp
  rw [hξ, hξ']
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ MonoidHom.ext_mint ?_⟩
  · simpa using DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  · simp [h]

/-- The group `W` acts on `[(g, z)]` through `g`. -/
theorem inr_mul_mk_mul_inr_inv (w : W) (x : WithConv (H →ₐ[k] K) × Kˣ) :
    inr w * mk hε σ hσ K x * (inr w)⁻¹ = mk hε σ hσ K (pointsAction σ K w x.1, x.2) := by
  rw [mk_apply, mk_apply, ← map_inv, ← inl_aut, CentralPushout.pointsAction_mapAut_mk]

/-! ### The homomorphism to `Kˣ` -/

/-- The homomorphism `d` from the C-group to `Kˣ`. It is trivial on `W`, and sends `[(g, z)]` to
`z²`. -/
def d : CGroup hε σ hσ K →* Kˣ :=
  SemidirectProduct.lift
    ((MonoidHom.eval (Multiplicative.ofAdd (1 : ℤ))).comp <|
      DiagonalizableGroup.pointsMulEquiv.toMonoidHom.comp <| BialgHom.mapDomain <|
        CentralPushout.toDiagonalizable hε (toMultiplicativeZMod_surjective 2)
          (toMultiplicativeZMod_comp_powMonoidHom 2)) 1 fun w ↦ MonoidHom.ext fun q ↦ by
    refine (congrArg (fun f ↦ DiagonalizableGroup.pointsMulEquiv f (Multiplicative.ofAdd 1))
      (CentralPushout.mapDomain_toDiagonalizable_pointsAction_mapAut ..)).trans ?_
    simp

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

/-! ### The homomorphism from the L-group -/

/-- The homomorphism from the L-group of `G` to the C-group. -/
def ofLGroup : LGroup σ K →* CGroup hε σ hσ K :=
  LGroup.map (_root_.CommHopfAlgCat.ofHom (CentralPushout.inl hε _)) (.id W) (fun w ↦ by
    ext1
    rw [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp,
      _root_.CommHopfAlgCat.hom_ofHom]
    refine (congrArg (BialgHom.comp _) (CentralPushout.mapAut_apply_asIso_hom_hom ..)).trans ?_
    exact CentralPushout.inl_comp_map ..) K

/-- On the first component, the homomorphism from the L-group is the homomorphism `G → E`. -/
@[simp]
theorem ofLGroup_left (x : LGroup σ K) :
    (ofLGroup hε σ hσ K x).left = BialgHom.mapDomain
      (CentralPushout.inl hε (toMultiplicativeZMod_surjective 2)) x.left :=
  LGroup.map_left ..

/-- The homomorphism from the L-group to the C-group is a homomorphism over `W`. -/
@[simp]
theorem ofLGroup_right (x : LGroup σ K) : (ofLGroup hε σ hσ K x).right = x.right :=
  LGroup.map_right ..

@[simp]
theorem ofLGroup_inl (g : WithConv (H →ₐ[k] K)) :
    ofLGroup hε σ hσ K (inl g) = mk hε σ hσ K (g, 1) := by
  rw [ofLGroup, LGroup.map_inl, mk_apply, map_one]
  exact congrArg inl (CentralPushout.mapDomain_inl ..)

@[simp]
theorem ofLGroup_inr (w : W) : ofLGroup hε σ hσ K (inr w) = inr w :=
  LGroup.map_inr ..

/-- The homomorphism from the L-group to the C-group is injective. -/
theorem ofLGroup_injective : Function.Injective (ofLGroup hε σ hσ K) :=
  LGroup.map_injective _ _ _ _ (CentralPushout.inl_surjective _ _) Function.injective_id

/-- The homomorphism from the L-group to the C-group is continuous. -/
theorem continuous_ofLGroup [TopologicalSpace K] [TopologicalSpace W] :
    Continuous (ofLGroup hε σ hσ K) :=
  LGroup.continuous_map _ _ _ K continuous_id

/-- **The L-group is the kernel of the homomorphism `d`** from the C-group to `Kˣ`. -/
theorem range_ofLGroup : (ofLGroup hε σ hσ K).range = (d hε σ hσ K).ker := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨y, rfl⟩
    rw [← inl_left_mul_inr_right y, MonoidHom.mem_ker, map_mul, map_mul, ofLGroup_inl,
      ofLGroup_inr, d_mk, d_inr, one_pow, one_mul]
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
