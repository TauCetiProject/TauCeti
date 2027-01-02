/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Restriction.Functor
public import TauCeti.RepresentationTheory.GaloisGerb.Weight.Basic
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.GroupTheory.GroupAction.Quotient.Basic
import TauCeti.RepresentationTheory.GaloisGerb.BandKernel
import TauCeti.RepresentationTheory.GaloisGerb.Restriction.Weights

/-!
# The essential image of restriction along a morphism of gerbs

Let `φ` be a homomorphism of gerbs over the same Galois group which on characters is a map
`f : Y → X`. All weights of a restriction along `φ` are in the range of `f`. If `φ` is surjective
and `f` is injective, the converse is true. Then the kernel of `φ` consists of points of the band
that are trivial on `Y`. So it acts trivially on a representation whose weights come from `Y`.

## Main results

* `GroupExtension.GerbRep.smul_eq_self_of_map_eq_one`: the kernel of `φ` acts trivially if all
  weights are in the range of `f`.
* `Representation.IntertwiningMap.gerbRepRestrictFunctor_essImage_iff`: a representation is in the
  essential image of restriction if and only if all its weights are in the range of `f`.

## References

* R. Kottwitz, *B(G) for all local and global fields*, 2014, §2.
-/

public section

open CategoryTheory TauCeti

universe v

variable {F K X Y E D : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup X] [AddCommGroup Y] [Group E] [Group D] [DecidableEq X]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    {T : GroupExtension (Multiplicative Y →* Kˣ) D (K ≃ₐ[F] K)}
    {ρ : Representation ℤ (K ≃ₐ[F] K) X} {τ : Representation ℤ (K ≃ₐ[F] K) Y}

namespace GroupExtension.GerbRep

variable (V : GerbRep.{_, _, _, _, v} S ρ) (f : Representation.IntertwiningMap τ ρ) (φ : E →* D)
    (hq : ∀ a, T.rightHom (φ a) = S.rightHom a)
    (hb : ∀ d, φ (S.inl d) = T.inl (d.comp f.toLinearMap.toAddMonoidHom.toMultiplicative))

include hq hb in
/-- If all weights of `V` are in the range of `f`, the kernel of `φ` acts trivially on `V`. -/
theorem smul_eq_self_of_map_eq_one (hw : ∀ x ∈ V.weights, x ∈ Set.range f) {a : E} (h : φ a = 1)
    (v : V.toEquivariant) : a • v = v := by
  obtain ⟨d, rfl⟩ : a ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, ← hq, h, map_one]
  have hd : d.comp f.toLinearMap.toAddMonoidHom.toMultiplicative = 1 :=
    T.inl_injective (by rw [← hb, h, map_one])
  refine (V.forall_inl_smul_eq_self_iff d).2 (fun x hx ↦ ?_) v
  obtain ⟨y, rfl⟩ := hw x hx
  exact DFunLike.congr_fun hd (.ofAdd y)

include hq hb in
/-- An element over a point `d` of the band of `T` acts on the weight space `f y` by `d y`. -/
private theorem smul_of_map_eq_inl {a : E} {y : Y} {d : Multiplicative Y →* Kˣ}
    (ha : φ a = T.inl d) (v : V.toEquivariant) (hv : v ∈ V.grading.piece (f y)) :
    a • v = (d (.ofAdd y) : K) • v := by
  obtain ⟨c, rfl⟩ : a ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, ← hq, ha, T.rightHom_inl]
  have hc : c.comp f.toLinearMap.toAddMonoidHom.toMultiplicative = d :=
    T.inl_injective (by rw [← hb, ha])
  rw [V.inl_smul (f y) c v hv, ← hc]
  simp only [MonoidHom.comp_apply, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
    toAdd_ofAdd, LinearMap.toAddMonoidHom_coe, Representation.IntertwiningMap.coe_toLinearMap]

variable [DecidableEq Y]

/-- The representation of `D` on the vector space of `V`: an element of `D` acts through any
preimage in `E`, and the weight space of `y` is the weight space of `f y` in `V`. -/
private noncomputable def descend (hφ : Function.Surjective φ) (hf : Function.Injective f)
    (hw : ∀ x ∈ V.weights, x ∈ Set.range f) : GerbRep.{_, _, _, _, v} T τ :=
  letI := MulSemiringAction.compHom K S.rightHom
  letI := MulSemiringAction.compHom K T.rightHom
  have hker (a : E) (h : φ a = 1) (v : V.toEquivariant) : a • v = v :=
    V.smul_eq_self_of_map_eq_one f φ hq hb hw h v
  letI : DistribMulAction D V.toEquivariant := φ.distribMulActionOfSurjective hφ hker
  have hsm (a : E) (v : V.toEquivariant) : φ a • v = a • v :=
    φ.smul_distribMulActionOfSurjective hφ hker a v
  letI : SMulDistribClass D K V.toEquivariant := ⟨fun d c v ↦ by
    obtain ⟨a, rfl⟩ := hφ d
    have hc : φ a • c = a • c := by
      rw [MulAction.compHom_smul_def S.rightHom, MulAction.compHom_smul_def T.rightHom, hq]
    rw [hsm, hsm, smul_distrib_smul, hc]⟩
  { toEquivariant := EquivariantModuleCat.of K D V.toEquivariant
    finite := V.finite
    grading := ⟨fun y ↦ V.grading.piece (f y), V.grading.isInternal.comp_of_injective hf
      fun x hx ↦ hw x ((V.mem_weights_iff x).2 hx)⟩
    inl_smul := by
      intro y d v hv
      obtain ⟨a, ha⟩ := hφ (T.inl d)
      rw [← ha]
      exact (hsm a v).trans (V.smul_of_map_eq_inl f φ hq hb ha v hv)
    smul_mem := by
      intro d y v hv
      obtain ⟨a, rfl⟩ := hφ d
      have h := V.smul_mem a (f y) v hv
      rw [← hsm, ← hq, ← Representation.IntertwiningMap.isIntertwining] at h
      exact h }

/-- An element `φ a` of `D` acts on the descended representation as `a` acts on `V`. -/
private theorem descend_smul (hφ : Function.Surjective φ) (hf : Function.Injective f)
    (hw : ∀ x ∈ V.weights, x ∈ Set.range f) (a : E) (v : V.toEquivariant) :
    -- The descended representation has the carrier of `V`, so `show` can change the type.
    φ a • (show (V.descend f φ hq hb hφ hf hw).toEquivariant from v) = a • v :=
  φ.smul_distribMulActionOfSurjective hφ
    (fun _ ↦ V.smul_eq_self_of_map_eq_one f φ hq hb hw) a v

/-- The weight space of `y` in the descended representation is the weight space of `f y` in `V`. -/
private theorem descend_piece (hφ : Function.Surjective φ) (hf : Function.Injective f)
    (hw : ∀ x ∈ V.weights, x ∈ Set.range f) (y : Y) :
    (V.descend f φ hq hb hφ hf hw).grading.piece y = V.grading.piece (f y) :=
  (rfl)

end GroupExtension.GerbRep

namespace Representation.IntertwiningMap

open GroupExtension

variable [DecidableEq Y] (f : Representation.IntertwiningMap τ ρ) (φ : E →* D)
    (hq : ∀ a, T.rightHom (φ a) = S.rightHom a)
    (hb : ∀ d, φ (S.inl d) = T.inl (d.comp f.toLinearMap.toAddMonoidHom.toMultiplicative))
    {V : GerbRep.{_, _, _, _, v} S ρ}

/-- All weights of a representation in the essential image of restriction are in the range of the
map `f` on weights. -/
theorem mem_range_of_gerbRepRestrictFunctor_essImage
    (h : (gerbRepRestrictFunctor f φ hq hb).essImage V) {x : X} (hx : x ∈ V.weights) :
    x ∈ Set.range f := by
  obtain ⟨W, ⟨e⟩⟩ := h
  have hW : x ∈ (W.restrict f φ hq hb).weights := (GerbRep.weights_eq_of_iso e).symm ▸ hx
  rw [GerbRep.weights_restrict, Multiset.mem_map] at hW
  obtain ⟨y, -, hy⟩ := hW
  exact ⟨y, hy⟩

/-- Let `φ` be surjective and let the map `f` on weights be injective. Then a representation is
isomorphic to a restriction along `φ` if and only if all its weights are in the range of `f`. -/
theorem gerbRepRestrictFunctor_essImage_iff (hφ : Function.Surjective φ)
    (hf : Function.Injective f) :
    (gerbRepRestrictFunctor f φ hq hb).essImage V ↔ ∀ x ∈ V.weights, x ∈ Set.range f := by
  refine ⟨fun h _ ↦ mem_range_of_gerbRepRestrictFunctor_essImage f φ hq hb h, fun hw ↦ ?_⟩
  let := MulSemiringAction.compHom K S.rightHom
  let W := V.descend f φ hq hb hφ hf hw
  -- The restricted carrier is definitionally the carrier of `V`, so `show` can change the type.
  have hWsm (a : E) (v : ((gerbRepRestrictFunctor f φ hq hb).obj W).toEquivariant) :
      (show V.toEquivariant from a • v) = a • (show V.toEquivariant from v) :=
    (W.restrict_smul f φ hq hb a v).trans (V.descend_smul f φ hq hb hφ hf hw a _)
  let u : (gerbRepRestrictFunctor f φ hq hb).obj W ⟶ V :=
    ⟨⟨(LinearMap.id : V.toEquivariant →ₗ[K] V.toEquivariant), hWsm⟩, by
      intro x v hv
      -- The object of the functor is `W.restrict f φ hq hb`, again on the carrier of `V`.
      have hv : v ∈ (W.restrict f φ hq hb).grading.piece x := hv
      rw [GerbRep.restrict_piece, funext (V.descend_piece f φ hq hb hφ hf hw)] at hv
      have hle : coarsenGrading (fun y ↦ V.grading.piece (f y)) f x ≤ V.grading.piece x :=
        coarsenGrading_le_iff.2 (by rintro y rfl; exact le_rfl)
      exact hle hv⟩
  have : IsIso u := GerbRep.isIso_of_bijective u Function.bijective_id
  exact ⟨W, ⟨asIso u⟩⟩

end Representation.IntertwiningMap
