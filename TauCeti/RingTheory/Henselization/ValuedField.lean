/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.Henselization.ValuationRing
public import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Henselian.Quotient
import TauCeti.RingTheory.Henselization.IndEtale
import TauCeti.RingTheory.Henselization.Local

/-!
# The henselization of a valued field

For a valuation subring `V` of a field `K`, let `Vʰ` be the henselization of the local ring `V`,
that is, `TauCeti.Henselization.algebra` of the maximal ideal of `V`. It is a valuation ring
(`TauCeti.Henselization.valuationRing_algebra`), and the *henselization of the valued field*
`(K, V)` is its fraction field `Kʰ = Frac Vʰ`, with `Vʰ` as valuation subring. No second
henselization is constructed: the ring of integers of `Kʰ` is the henselization of the local
ring `V`.

The field `K` is the fraction field of `V`, so the injective map `V → Vʰ → Kʰ` extends to `K`.
Since `V → Vʰ` is a local homomorphism (`TauCeti.Henselization.isLocalHom_algebraMap`), the
valuation subring `Vʰ` of `Kʰ` lies over `V`. Henselization of a local ring does not change the
order of any quotient (`TauCeti.Henselization.natCard_quotient_map`), so `V ⧸ aV` and `Vʰ ⧸ aVʰ`
have the same order. Since `Vʰ` is ind-étale over `V`, the field `Kʰ` is algebraic over `K`.

An *extension of valued fields* `(K, V) → (M, W)` is a field map `f : K → M` with
`W.comap f = V`. When `W` is henselian, every such extension extends uniquely to an extension of
valued fields `(Kʰ, Vʰ) → (M, W)`. This is the universal property of `Kʰ` among henselian valued
fields, deduced from that of `Vʰ` among henselian local rings
(`TauCeti.Henselization.existsUnique_isLocalHom`): a map out of `Vʰ` into the domain `W` is
injective because `Vʰ` is algebraic over `V`, so it extends to the fraction field `Kʰ`. It makes
the henselization functorial in extensions of valued fields, and shows that `V` is henselian
exactly when `K → Kʰ` is an isomorphism.

## Main definitions and results

* `ValuationSubring.HenselizationField V`: the henselization `Kʰ = Frac Vʰ` of `(K, V)`, with its
  `K`-algebra structure.
* `ValuationSubring.henselization V`: the valuation subring `Vʰ` of `Kʰ`, a henselian local ring.
* `ValuationSubring.henselizationEquiv V`: the isomorphism of `Vʰ` with this valuation subring.
* `ValuationSubring.comap_henselization`: `Vʰ` lies over `V`.
* `ValuationSubring.natCard_quotient_span_henselizationEquiv`: for `a ∈ V`, the quotients
  `V ⧸ aV` and `Vʰ ⧸ aVʰ` have the same order (both infinite, or both finite of equal size).
* `ValuationSubring.natCard_quotient_span_natCast_henselization`: the same for `a` a natural
  number.
* `ValuationSubring.isAlgebraic_henselizationField`: `Kʰ` is algebraic over `K`.
* `ValuationSubring.henselizationLift`, `ValuationSubring.existsUnique_henselizationLift`: the
  universal property of `Kʰ` among henselian valued fields.
* `ValuationSubring.henselizationLiftAlgHom`: the same map for a `K`-algebra, as a `K`-algebra
  map, with its universal property `ValuationSubring.comap_henselizationLiftAlgHom` and
  `ValuationSubring.eq_henselizationLiftAlgHom`.
* `ValuationSubring.henselizationMap`: the extension of valued fields `Kʰ → Lʰ` induced by an
  extension `(K, V) → (L, W)`, compatible with identities and composition.
* `ValuationSubring.henselianLocalRing_iff_bijective_algebraMap`: `V` is henselian exactly when
  `K → Kʰ` is bijective.

* `ValuationSubring.exists_root_henselizationField_of_eval_mem_nonunits`: root existence
  in `Kʰ` from an approximate simple root over the base valuation ring.
* `ValuationSubring.nonempty_algHom_henselizationField_iff_forall_nonempty_algHom`:
  embeddings into the henselization are characterized by all compatible henselian extensions.

## References

* [Stacks Project, Lemma 15.127.6](https://stacks.math.columbia.edu/tag/0ASK)
* [Stacks Project, Lemma 15.12.3](https://stacks.math.columbia.edu/tag/0A03), the universal
  property of the henselization of a local ring.
* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005, §5.2,
  the henselization of a valued field and its universal property.
* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  Lemma 3.9.
* M. Temkin, *Tame distillation and desingularization by p-alterations*, Annals of Mathematics
  186 (2017), 97–126, §2.2.2.
-/

public section

open IsLocalRing

universe u

namespace ValuationSubring

variable {K : Type u} [Field K] (V : ValuationSubring K)

/-- The henselization `Kʰ` of the valued field `(K, V)`: the fraction field of the henselization
`Vʰ` of the local ring `V`. -/
abbrev HenselizationField : Type u :=
  FractionRing (TauCeti.Henselization.algebra (maximalIdeal V))

/-- The structure map `V → Kʰ` is injective. -/
theorem algebraMap_henselizationField_injective :
    Function.Injective (algebraMap V V.HenselizationField) := by
  rw [IsScalarTower.algebraMap_eq V (TauCeti.Henselization.algebra (maximalIdeal V)),
    RingHom.coe_comp]
  exact (IsFractionRing.injective _ _).comp (FaithfulSMul.algebraMap_injective _ _)

/-- The field `K` embeds into its henselization `Kʰ`, extending `V → Kʰ` from the fraction field
`K` of `V`. -/
noncomputable instance : Algebra K V.HenselizationField :=
  (IsFractionRing.lift (K := K) V.algebraMap_henselizationField_injective).toAlgebra

instance : IsScalarTower V K V.HenselizationField :=
  .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap (K := K)
    V.algebraMap_henselizationField_injective x).symm

/-- The henselization `Vʰ` of `V`, as a valuation subring of the henselization `Kʰ` of
`(K, V)`. -/
noncomputable def henselization : ValuationSubring V.HenselizationField :=
  (ValuationRing.valuation (TauCeti.Henselization.algebra (maximalIdeal V))
    V.HenselizationField).valuationSubring

variable {V} in
/-- The elements of `henselization V` are the images of the elements of `Vʰ`. -/
theorem mem_henselization_iff {x : V.HenselizationField} :
    x ∈ V.henselization ↔
      ∃ a : TauCeti.Henselization.algebra (maximalIdeal V), algebraMap _ _ a = x :=
  ValuationRing.mem_integer_iff _ _ x

@[simp]
theorem algebraMap_mem_henselization (a : TauCeti.Henselization.algebra (maximalIdeal V)) :
    algebraMap _ V.HenselizationField a ∈ V.henselization :=
  mem_henselization_iff.mpr ⟨a, rfl⟩

/-- The henselization `Vʰ` of the local ring `V` is isomorphic to the valuation subring
`henselization V` of `Kʰ`, through the structure map `Vʰ → Kʰ`. -/
noncomputable def henselizationEquiv :
    TauCeti.Henselization.algebra (maximalIdeal V) ≃+* V.henselization :=
  ValuationRing.equivInteger _ V.HenselizationField

@[simp]
theorem coe_henselizationEquiv (a : TauCeti.Henselization.algebra (maximalIdeal V)) :
    (V.henselizationEquiv a : V.HenselizationField) = algebraMap _ _ a :=
  ValuationRing.coe_equivInteger_apply _ _ a

/-- The henselization `Vʰ` lies over `V`: its preimage in `K` is `V`. -/
theorem comap_henselization :
    V.henselization.comap (algebraMap K V.HenselizationField) = V := by
  refine comap_eq_of_map_maximalIdeal_le
    (algebraMap V (TauCeti.Henselization.algebra (maximalIdeal V)))
    (algebraMap _ V.HenselizationField) (Q := maximalIdeal _)
    (Ideal.map_le_iff_le_comap.mpr (map_nonunit _)) (algebraMap_mem_henselization V)
    (fun a ha ↦ ?_) _ fun x ↦ ?_
  · rw [← coe_henselizationEquiv, coe_mem_nonunits_iff]
    exact map_nonunit (V.henselizationEquiv : _ →+* V.henselization) a ha
  · exact (IsScalarTower.algebraMap_apply V K _ x).symm.trans
      (IsScalarTower.algebraMap_apply V _ _ x)

/-- Henselization does not change the order of a principal quotient: `Vʰ ⧸ aVʰ` and `V ⧸ aV`
have the same cardinality for every `a ∈ V`, with the junk value `0` of `Nat.card` on both sides
when they are infinite. -/
theorem natCard_quotient_span_henselizationEquiv (a : V) :
    Nat.card (V.henselization ⧸
        Ideal.span {V.henselizationEquiv (algebraMap V (TauCeti.Henselization.algebra
          (maximalIdeal V)) a)}) =
      Nat.card (V ⧸ Ideal.span {a}) := by
  let A := TauCeti.Henselization.algebra (maximalIdeal V)
  have hW : ((Ideal.span {a}).map (algebraMap V A)).map
      (V.henselizationEquiv : A →+* V.henselization) =
        Ideal.span {V.henselizationEquiv (algebraMap V A a)} := by
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
    rfl
  rw [← Nat.card_congr (Ideal.quotientEquiv _ _ V.henselizationEquiv hW.symm).toEquiv,
    TauCeti.Henselization.natCard_quotient_map]

/-- Henselization does not change the order of the quotient by a natural number `n`. -/
theorem natCard_quotient_span_natCast_henselization (n : ℕ) :
    Nat.card (V.henselization ⧸ Ideal.span {(n : V.henselization)}) =
      Nat.card (V ⧸ Ideal.span {(n : V)}) := by
  simpa using V.natCard_quotient_span_henselizationEquiv n

/-- The henselization `Vʰ`, as a valuation subring of `Kʰ`, is a henselian local ring. -/
instance henselianLocalRing_henselization : HenselianLocalRing V.henselization :=
  V.henselizationEquiv.henselianLocalRing

open Polynomial in
/-- **Root existence in the henselization.** Let `W` be a valuation subring of the field `K`.
If a polynomial with coefficients in `W` has a point `x ∈ W` at which its value lies in the
maximal ideal of `W` and its derivative has multiplicative valuation one, then it has a root
in the henselization of `K` at `W`. -/
theorem exists_root_henselizationField_of_eval_mem_nonunits (W : ValuationSubring K) (p : K[X])
    (hcoeff : ∀ n, p.coeff n ∈ W) {x : K} (hx : x ∈ W)
    (hpx : p.eval x ∈ W.nonunits) (hdx : W.valuation ((derivative p).eval x) = 1) :
    ∃ y : W.HenselizationField, aeval y p = 0 := by
  let H := TauCeti.Henselization.algebra (maximalIdeal W)
  have hlift : p ∈ Polynomial.lifts (algebraMap W K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n ↦ ⟨⟨p.coeff n, hcoeff n⟩, algebraMap_apply W _⟩
  obtain ⟨pW, hpW⟩ := (Polynomial.mem_lifts p).mp hlift
  let q := pW.map (algebraMap W H)
  let xW : W := ⟨x, hx⟩
  -- Evaluating a polynomial over W and then passing to K is evaluating the mapped polynomial.
  have heval (r : W[X]) :
      algebraMap W K (r.eval xW) = (r.map (algebraMap W K)).eval x := by
    rw [← Polynomial.eval_map_apply, algebraMap_apply]
  have hroot : q.eval (algebraMap W H xW) ∈ maximalIdeal H := by
    simp only [q, eval_map_apply]
    rw [TauCeti.Henselization.maximalIdeal_eq_extended]
    apply Ideal.mem_map_of_mem
    rw [← coe_mem_nonunits_iff, ← algebraMap_apply W, heval, hpW]
    exact hpx
  have hunit : IsUnit ((derivative q).eval (algebraMap W H xW)) := by
    simp only [q, derivative_map, eval_map_apply]
    apply IsUnit.map
    rw [valuation_eq_one_iff, ← algebraMap_apply W, heval, ← derivative_map, hpW]
    exact hdx
  obtain ⟨y, hy, -⟩ := HenselianLocalRing.exists_isRoot hroot hunit
  refine ⟨algebraMap H W.HenselizationField y, ?_⟩
  have hy' : aeval y pW = 0 := by
    simpa only [q, eval_map, aeval_def] using hy.eq_zero
  rw [← hpW, aeval_map_algebraMap, aeval_algebraMap_apply, hy', map_zero]

/-- The henselization `Kʰ` of `(K, V)` is algebraic over `K`. -/
instance isAlgebraic_henselizationField : Algebra.IsAlgebraic K V.HenselizationField :=
  (IsFractionRing.comap_isAlgebraic_iff (A := V) (K := K)).mp <|
    (IsFractionRing.isAlgebraic_iff' V (TauCeti.Henselization.algebra (maximalIdeal V)) _).mp
      inferInstance

section Lift

variable {V} {M : Type*} [Field M] {W : ValuationSubring M} [HenselianLocalRing W]
  (f : K →+* M) (hf : W.comap f = V)

/-- The restriction `V → W` of a field map `f : K → M` with `W.comap f = V`. -/
private noncomputable abbrev restrictComap : V →+* W :=
  f.restrict V W fun _ hx ↦ mem_comap.mp (hf.symm ▸ hx)

/-- The local homomorphism `Vʰ → W` extending `V → W`, given by the universal property of the
henselization of the local ring `V`. -/
private noncomputable def liftInt : TauCeti.Henselization.algebra (maximalIdeal V) →+* W :=
  have := isLocalHom_restrict W f hf.symm
  letI := (restrictComap f hf).toAlgebra
  (TauCeti.Henselization.lift (J := maximalIdeal W) (map_maximalIdeal_le _)).toRingHom

/-- `liftInt f hf` is the universal map `TauCeti.Henselization.lift` out of `Vʰ`, as a ring map.
The proofs about `liftInt` rewrite with this to use the API of `lift`. -/
private theorem liftInt_eq :
    haveI := isLocalHom_restrict W f hf.symm
    letI := (restrictComap f hf).toAlgebra
    liftInt f hf =
      (TauCeti.Henselization.lift (J := maximalIdeal W) (map_maximalIdeal_le _)).toRingHom :=
  rfl

private theorem liftInt_algebraMap (v : V) :
    liftInt f hf (algebraMap V _ v) = restrictComap f hf v := by
  let := (restrictComap f hf).toAlgebra
  rw [liftInt_eq, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
    RingHom.algebraMap_toAlgebra]

private theorem coe_liftInt_algebraMap (v : V) :
    (liftInt f hf (algebraMap V _ v) : M) = f v := by
  rw [liftInt_algebraMap, RingHom.coe_restrict_apply]

private theorem liftInt_injective : Function.Injective (W.subtype.comp (liftInt f hf)) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  by_contra hx0
  refine Ideal.under_ne_bot_of_algebraic_mem hx0 (RingHom.mem_ker.mpr hx)
    (Algebra.IsAlgebraic.isAlgebraic (R := V) x) (eq_bot_iff.mpr fun v hv ↦ ?_)
  have hv : f v = 0 := by
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, W.coe_subtype,
      coe_liftInt_algebraMap] at hv
    exact hv
  rw [map_eq_zero] at hv
  exact (Submodule.mem_bot V).mpr (Subtype.ext hv)

/-- **The universal property of the henselization of a valued field.** An extension of valued
fields `f : (K, V) → (M, W)` into a henselian valued field extends to `Kʰ`: this is the map
`Kʰ → M` (`ValuationSubring.henselizationLift_algebraMap`), with `W.comap` equal to `Vʰ`
(`ValuationSubring.comap_henselizationLift`). It is the unique such map
(`ValuationSubring.eq_henselizationLift`). -/
noncomputable def henselizationLift : V.HenselizationField →+* M :=
  IsFractionRing.lift (liftInt_injective f hf)

/-- `henselizationLift f hf` extends `f`. -/
@[simp]
theorem henselizationLift_algebraMap (x : K) :
    henselizationLift f hf (algebraMap K V.HenselizationField x) = f x := by
  have h : (henselizationLift f hf).comp (algebraMap K V.HenselizationField) = f :=
    IsLocalization.ringHom_ext (nonZeroDivisors V) <| RingHom.ext fun v ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply V (TauCeti.Henselization.algebra (maximalIdeal V))]
      simp [henselizationLift, IsFractionRing.lift_algebraMap, coe_liftInt_algebraMap]
  exact DFunLike.congr_fun h x

/-- `henselizationLift f hf` extends `f`, as an equality of ring maps. -/
@[simp]
theorem henselizationLift_comp_algebraMap :
    (henselizationLift f hf).comp (algebraMap K V.HenselizationField) = f :=
  RingHom.ext (henselizationLift_algebraMap f hf)

/-- `henselizationLift f hf` restricts to `liftInt f hf` on `Vʰ`. -/
private theorem henselizationLift_algebraMap_algebra
    (a : TauCeti.Henselization.algebra (maximalIdeal V)) :
    henselizationLift f hf (algebraMap _ V.HenselizationField a) = liftInt f hf a :=
  IsFractionRing.lift_algebraMap (liftInt_injective f hf) a

/-- `liftInt f hf` carries the maximal ideal of `Vʰ` into that of `W`. -/
private theorem map_maximalIdeal_liftInt_le :
    (maximalIdeal (TauCeti.Henselization.algebra (maximalIdeal V))).map (liftInt f hf) ≤
      maximalIdeal W := by
  have := isLocalHom_restrict W f hf.symm
  let := (restrictComap f hf).toAlgebra
  rw [TauCeti.Henselization.maximalIdeal_eq_extended, liftInt_eq]
  exact (TauCeti.Henselization.map_extended _ _).trans_le (map_maximalIdeal_le _)

/-- `henselizationLift f hf` pulls `W` back to `Vʰ`: it is an extension of valued fields from
`(Kʰ, Vʰ)` to `(M, W)`. -/
theorem comap_henselizationLift : W.comap (henselizationLift f hf) = V.henselization :=
  comap_eq_of_map_maximalIdeal_le (V.henselizationEquiv.symm : V.henselization →+* _)
    (W.subtype.comp (liftInt f hf)) (map_maximalIdeal_le _) (fun a ↦ (liftInt f hf a).prop)
    (fun a ha ↦ coe_mem_nonunits_iff.mpr <|
      map_maximalIdeal_liftInt_le f hf (Ideal.mem_map_of_mem _ ha))
    _ fun x ↦ by
      conv_lhs => rw [← V.henselizationEquiv.apply_symm_apply x, coe_henselizationEquiv]
      exact henselizationLift_algebraMap_algebra f hf _

/-- **Uniqueness in the universal property of the henselization of a valued field.** A field map
`Kʰ → M` extending `f` and carrying `Vʰ` into `W` is `henselizationLift f hf`. -/
theorem eq_henselizationLift (g : V.HenselizationField →+* M)
    (hg : g.comp (algebraMap K V.HenselizationField) = f) (hgW : V.henselization ≤ W.comap g) :
    g = henselizationLift f hf := by
  have := isLocalHom_restrict W f hf.symm
  let g' := (g.comp (algebraMap (TauCeti.Henselization.algebra (maximalIdeal V))
    V.HenselizationField)).codRestrict W fun a ↦
      mem_comap.mp (hgW (algebraMap_mem_henselization V a))
  have hg' : g'.comp (algebraMap V _) = restrictComap f hf := RingHom.ext fun v ↦ Subtype.ext <| by
    simp only [g', RingHom.comp_apply, RingHom.codRestrict_apply]
    rw [← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply V K V.HenselizationField]
    exact DFunLike.congr_fun hg _
  have he : g' = liftInt f hf :=
    TauCeti.Henselization.ringHom_ext_of_map_le_jacobson
      (hg'.trans (RingHom.ext (liftInt_algebraMap f hf)).symm)
      (hg' ▸ (map_maximalIdeal_le _).trans (IsLocalRing.ringJacobson_eq_maximalIdeal W).ge)
  refine IsLocalization.ringHom_ext
    (nonZeroDivisors (TauCeti.Henselization.algebra (maximalIdeal V))) <| RingHom.ext fun a ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, henselizationLift_algebraMap_algebra, ← he]
  simp only [g', RingHom.codRestrict_apply, RingHom.comp_apply]

include hf in
/-- **The universal property of the henselization of a valued field.** Every extension of valued
fields from `(K, V)` into a henselian valued field `(M, W)` extends uniquely to an extension of
valued fields from `(Kʰ, Vʰ)`. -/
theorem existsUnique_henselizationLift :
    ∃! g : V.HenselizationField →+* M,
      g.comp (algebraMap K V.HenselizationField) = f ∧ W.comap g = V.henselization :=
  ⟨henselizationLift f hf, ⟨henselizationLift_comp_algebraMap f hf,
    comap_henselizationLift f hf⟩, fun g ⟨hg, hgW⟩ ↦ eq_henselizationLift f hf g hg hgW.ge⟩

end Lift

section LiftAlgHom

variable {V} {M : Type*} [Field M] [Algebra K M] {W : ValuationSubring M} [HenselianLocalRing W]
  (hf : W.comap (algebraMap K M) = V)

/-- `ValuationSubring.henselizationLift` for the structure map of a `K`-algebra `M`, as a
`K`-algebra map `Kʰ → M`. It pulls `W` back to `Vʰ`
(`ValuationSubring.comap_henselizationLiftAlgHom`), and it is the unique such `K`-algebra map
(`ValuationSubring.eq_henselizationLiftAlgHom`). -/
noncomputable def henselizationLiftAlgHom : V.HenselizationField →ₐ[K] M :=
  { henselizationLift (algebraMap K M) hf with
    commutes' := henselizationLift_algebraMap _ hf }

/-- The underlying ring map of `henselizationLiftAlgHom hf` is `henselizationLift`. -/
@[simp]
theorem toRingHom_henselizationLiftAlgHom :
    (henselizationLiftAlgHom hf : V.HenselizationField →+* M) =
      henselizationLift (algebraMap K M) hf :=
  (rfl)

/-- The underlying function of `henselizationLiftAlgHom hf` is that of `henselizationLift`. -/
@[simp]
theorem coe_henselizationLiftAlgHom :
    ⇑(henselizationLiftAlgHom hf) = henselizationLift (algebraMap K M) hf :=
  (rfl)

/-- `henselizationLiftAlgHom hf` is `henselizationLift` pointwise. -/
theorem henselizationLiftAlgHom_apply (x : V.HenselizationField) :
    henselizationLiftAlgHom hf x = henselizationLift (algebraMap K M) hf x :=
  (rfl)

/-- `henselizationLiftAlgHom hf` pulls `W` back to `Vʰ`: it is an extension of valued fields from
`(Kʰ, Vʰ)` to `(M, W)`. -/
theorem comap_henselizationLiftAlgHom :
    W.comap (henselizationLiftAlgHom hf : V.HenselizationField →+* M) = V.henselization := by
  rw [toRingHom_henselizationLiftAlgHom, comap_henselizationLift]

/-- **Uniqueness in the universal property of the henselization, for `K`-algebras.** A `K`-algebra
map `Kʰ → M` carrying `Vʰ` into `W` is `henselizationLiftAlgHom hf`. -/
theorem eq_henselizationLiftAlgHom (g : V.HenselizationField →ₐ[K] M)
    (hgW : V.henselization ≤ W.comap (g : V.HenselizationField →+* M)) :
    g = henselizationLiftAlgHom hf :=
  AlgHom.toRingHom_injective <| by
    rw [toRingHom_henselizationLiftAlgHom]
    exact eq_henselizationLift _ hf _ g.comp_algebraMap hgW

end LiftAlgHom

section Map

variable {V} {L : Type*} [Field L] {W : ValuationSubring L} (f : K →+* L)

/-- **Functoriality of the henselization of a valued field.** An extension of valued fields
`f : (K, V) → (L, W)` induces the extension of valued fields `Kʰ → Lʰ` given by the universal
property of `Kʰ`. -/
noncomputable def henselizationMap (hf : W.comap f = V) :
    V.HenselizationField →+* W.HenselizationField :=
  henselizationLift ((algebraMap L W.HenselizationField).comp f) <| by
    rw [← comap_comap, comap_henselization, hf]

/-- The map of henselizations extends the extension of valued fields `f`. -/
@[simp]
theorem henselizationMap_algebraMap (hf : W.comap f = V) (x : K) :
    henselizationMap f hf (algebraMap K V.HenselizationField x) =
      algebraMap L W.HenselizationField (f x) :=
  henselizationLift_algebraMap _ _ x

/-- The map of henselizations is an extension of valued fields: it pulls `Wʰ` back to `Vʰ`. -/
theorem comap_henselizationMap (hf : W.comap f = V) :
    W.henselization.comap (henselizationMap f hf) = V.henselization :=
  comap_henselizationLift _ _

/-- The identity of `(K, V)` induces the identity of `Kʰ`. -/
@[simp]
theorem henselizationMap_id :
    henselizationMap (RingHom.id K) (comap_id V) = RingHom.id V.HenselizationField :=
  (eq_henselizationLift _ _ _ (RingHom.id_comp _) (comap_id _).ge).symm

/-- The map of henselizations induced by a composite of extensions of valued fields is the
composite of the induced maps. -/
theorem henselizationMap_comp (hf : W.comap f = V) {N : Type*} [Field N]
    {U : ValuationSubring N} (g : L →+* N) (hg : U.comap g = W) :
    henselizationMap (g.comp f) (by rw [← comap_comap, hg, hf]) =
      (henselizationMap g hg).comp (henselizationMap f hf) := by
  refine (eq_henselizationLift _ _ _ (RingHom.ext fun x ↦ ?_) ?_).symm
  · simp
  · rw [← comap_comap, comap_henselizationMap, comap_henselizationMap]

end Map

/-- **Henselian valued fields are their own henselizations.** The valuation subring `V` of `K`
is henselian exactly when the structure map `K → Kʰ` is bijective. -/
theorem henselianLocalRing_iff_bijective_algebraMap :
    HenselianLocalRing V ↔ Function.Bijective (algebraMap K V.HenselizationField) := by
  refine ⟨fun _ ↦ ⟨(algebraMap K _).injective, fun x ↦ ?_⟩, fun h ↦ ?_⟩
  · -- The universal property of `Kʰ` applied to `(K, V)` itself gives a retraction `r` of the
    -- structure map `ι : K → Kʰ`; by uniqueness of the extensions of `ι`, `ι ∘ r` is the identity.
    let r := henselizationLift (RingHom.id K) (comap_id V)
    have hr : (algebraMap K V.HenselizationField).comp r = RingHom.id _ :=
      (eq_henselizationLift _ V.comap_henselization _ (by
        rw [RingHom.comp_assoc, henselizationLift_comp_algebraMap, RingHom.comp_id])
        (by rw [← comap_comap, comap_henselization, comap_henselizationLift])).trans
      (eq_henselizationLift _ V.comap_henselization _ (RingHom.id_comp _) (comap_id _).ge).symm
    exact ⟨r x, DFunLike.congr_fun hr x⟩
  · let e := RingEquiv.ofBijective (algebraMap K V.HenselizationField) h
    let e' := (e.valuationSubringComap V.henselization).symm
    have := e'.henselianLocalRing
    rwa [show (e : K →+* V.HenselizationField) = algebraMap K _ from
      RingHom.ext (RingEquiv.ofBijective_apply _ h), comap_henselization] at this

universe uEmbedding vEmbedding

/-- An extension `E/K` embeds into the henselization at `V` if and only if it embeds into every
extension `L/K` in the universe of `K` equipped with a henselian valuation subring `W` whose
comap along `algebraMap K L` is `V`. -/
theorem nonempty_algHom_henselizationField_iff_forall_nonempty_algHom
    {K : Type uEmbedding} [Field K] (V : ValuationSubring K)
    {E : Type vEmbedding} [Field E] [Algebra K E] :
    Nonempty (E →ₐ[K] V.HenselizationField) ↔
      ∀ (L : Type uEmbedding) [Field L] [Algebra K L] (W : ValuationSubring L),
        HenselianLocalRing W → W.comap (algebraMap K L) = V →
          Nonempty (E →ₐ[K] L) := by
  constructor
  · rintro ⟨e⟩ L _ _ W _ hW
    exact ⟨(ValuationSubring.henselizationLiftAlgHom hW).comp e⟩
  · intro h
    exact h _ _ inferInstance (ValuationSubring.comap_henselization V)

end ValuationSubring
