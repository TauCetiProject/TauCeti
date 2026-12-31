/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Adjoint
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.ArthurHom
import TauCeti.RepresentationTheory.Langlands.ArthurHom.Weights
import TauCeti.RepresentationTheory.WeilDeligne.Geometric.Basic
import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.MonodromyUnique
import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Sl2Triple
import TauCeti.RepresentationTheory.WeilDeligne.Special

/-!
# Essentially tempered Weil–Deligne parameters

Let `G` be an affine group over a field `E` with Lie algebra `𝔤`, for example the dual group of a
reductive group over a local field, and let `ι : E → ℂ` be a field embedding, for instance an
isomorphism from an algebraic closure of `ℚ_ℓ`. A Weil–Deligne parameter `D = (φ, N)` with values
in `G` is *essentially tempered at `ι`* (`TauCeti.GroupWeilDeligneParameter.IsEssentiallyTempered`)
if it is associated with a homomorphism `ψ` from `W × SL₂` to `G`
(`TauCeti.GroupWeilDeligneParameter.ofArthurHom`) such that the image of `Ad ∘ ψ|_W` is bounded at
`ι`. The condition concerns the image of `ψ|_W` in the adjoint representation only, so it does not
constrain the values of `φ` in the centre of `G`.

Suppose that `E` is algebraically closed, that `G` is of finite type, that `1 < q`, that there is a
geometric Frobenius lift `Φ`, that is, `deg Φ = -1`, that the inertia image of `Ad ∘ φ` is finite
and that `Ad ∘ φ` is Frobenius semisimple. Then `D` is essentially tempered at `ι` if and only if
the `ι`-weight parts of `Ad(φ(Φ))` are a monodromy grading of `ad N` centred at `0`
(`TauCeti.GroupWeilDeligneParameter.isEssentiallyTempered_iff_isMonodromyGrading`). This is the
condition that `Ad ∘ D` is pure of weight `0` at `ι`. The construction of `ψ` from the grading works
for every square root `χ` of `w ↦ q ^ deg w`, so the choice of `χ` does not matter.

For `q ≠ 1` and in the presence of a geometric Frobenius lift, it follows that a given `φ` has at
most one essentially tempered completion `(φ, N)` at `ι`, up to conjugation by the points of any
closed subgroup with the full Lie algebra, such as the dual group in an L-group
(`TauCeti.GroupWeilDeligneParameter.IsEssentiallyTempered.exists_conj_eq`). Neither reductivity of
`G`, nor semisimplicity of `φ`, nor finiteness of the inertia image is needed for this. The
completion does not depend on `ι` either: completions that are essentially tempered at different
embeddings are conjugate. For `q = 1` uniqueness fails: a trivial `φ` with values in `SL₂` has
essentially tempered completions with `N = 0` and with `N ≠ 0`.

If `Ad ∘ φ` is Frobenius semisimple with finite inertia image, and the adjoint composite is pure of
weight `0` in the sense of Weil numbers, then the parameter is essentially tempered at every `ι`
(`TauCeti.GroupWeilDeligneParameter.isEssentiallyTempered_of_isPure_adjointComp`). Conversely,
essential temperedness at one `ι` does not imply that the eigenvalues are algebraic.

## Main definitions

* `TauCeti.GroupWeilDeligneParameter.IsEssentiallyTempered`: essential temperedness at `ι`.

## Main results

* `TauCeti.GroupWeilDeligneParameter.isEssentiallyTempered_iff_isMonodromyGrading`: the criterion in
  terms of `ι`-weights.
* `TauCeti.GroupWeilDeligneParameter.isEssentiallyTempered_iff_of_N_eq_zero`: without monodromy,
  the condition says that `Ad ∘ φ` is bounded at `ι`.
* `TauCeti.GroupWeilDeligneParameter.isEssentiallyTempered_conj_iff`: invariance under conjugation.
* `TauCeti.GroupWeilDeligneParameter.isEssentiallyTempered_centralTwist_iff`: invariance under
  twisting by a homomorphism to the centre of `G`.
* `TauCeti.GroupWeilDeligneParameter.isEssentiallyTempered_of_isPure_adjointComp`: the comparison
  with purity in the sense of Weil numbers.
* `TauCeti.GroupWeilDeligneParameter.IsEssentiallyTempered.iotaWeightPart_le_comap`: the
  `ι`-weight parts of an essentially tempered parameter are stable under `Ad ∘ φ`.
* `TauCeti.GroupWeilDeligneParameter.IsEssentiallyTempered.exists_conj_eq` and
  `TauCeti.GroupWeilDeligneParameter.IsEssentiallyTempered.exists_conj_eq_iff`: uniqueness of the
  essentially tempered completion.

## References

* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1,
  Definitions 3.1–3.3 and Lemma 3.5. The existence of `ψ` uses the `sl₂` triple of the weight
  grading in place of a general completion of `N`.
* R. Taylor, T. Yoshida, *Compatibility of local and global Langlands correspondences*, J. Amer.
  Math. Soc. 20 (2007), Lemma 1.4, for `GLₙ`.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.
-/

public section

open Module TauCeti.Langlands WithConv
open scoped IsMulCommutative

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Derivation.adjointComodule

namespace TauCeti.GroupWeilDeligneParameter

universe u

variable {E : Type u} [Field E] {H : CommHopfAlgCat.{u} E} {W : Type*} [Group W]
  [TopologicalSpace W] {deg : W →* Multiplicative ℤ} {q : ℕ}
  {D D' : GroupWeilDeligneParameter E W H deg q} {ι : E →+* ℂ} {Φ : W}

section Definition

variable [Module.Finite E (Bialgebra.CotangentSpace E H)]

/-- A Weil–Deligne parameter `(φ, N)` with values in `G` is **essentially tempered at the
embedding** `ι : E → ℂ` if it is associated with a homomorphism `ψ` from `W × SL₂` to `G`, for some
square root `χ` of the character `w ↦ q ^ deg w`, such that the composite of the restriction of `ψ`
to `W` with the adjoint representation is bounded at `ι`. -/
def IsEssentiallyTempered (ι : E →+* ℂ) (D : GroupWeilDeligneParameter E W H deg q) : Prop :=
  ∃ (ψ : ArthurHom W H) (χ : W →* Eˣ) (hχ : ∀ w, (χ w : E) ^ 2 = (q : E) ^ (deg w).toAdd)
    (hψ : IsOpen ((ψ.langlandsHom χ).ker : Set W)), D = ofArthurHom ψ χ hχ hψ ∧
      Representation.IsIotaBounded ι ((Comodule.basePointsRepresentation (H := H)
        (Module.Dual E (Bialgebra.CotangentSpace E H))).comp ψ.weil)

/-- Unfolding lemma for `TauCeti.GroupWeilDeligneParameter.IsEssentiallyTempered`. -/
theorem isEssentiallyTempered_iff_exists :
    D.IsEssentiallyTempered ι ↔
      ∃ (ψ : ArthurHom W H) (χ : W →* Eˣ) (hχ : ∀ w, (χ w : E) ^ 2 = (q : E) ^ (deg w).toAdd)
        (hψ : IsOpen ((ψ.langlandsHom χ).ker : Set W)), D = ofArthurHom ψ χ hχ hψ ∧
          Representation.IsIotaBounded ι ((Comodule.basePointsRepresentation (H := H)
            (Module.Dual E (Bialgebra.CotangentSpace E H))).comp ψ.weil) :=
  Iff.rfl

variable [SeparatelyContinuousMul W]

/-- A conjugate of an essentially tempered parameter is essentially tempered. -/
theorem IsEssentiallyTempered.conj (h : D.IsEssentiallyTempered ι) (g : WithConv (H →ₐ[E] E)) :
    (D.conj g).IsEssentiallyTempered ι := by
  obtain ⟨ψ, χ, hχ, hψ, rfl, hb⟩ := h
  refine ⟨g • ψ, χ, hχ, _, conj_ofArthurHom ψ χ hχ hψ g, hb.of_surjective
    (ρ' := (Comodule.basePointsRepresentation (H := H) _).comp (g • ψ).weil)
    ⟨Comodule.basePointsRepresentation (H := H) _ g, fun w ↦ LinearMap.ext fun x ↦ ?_⟩
    (Representation.apply_bijective _ g).surjective⟩
  simp only [LinearMap.comp_apply, MonoidHom.comp_apply, ψ.weil_smul_apply, map_mul,
    mul_apply_eq_comp, Representation.inv_self_apply]

/-- Essential temperedness is invariant under conjugation by the points of the group. -/
@[simp]
theorem isEssentiallyTempered_conj_iff (g : WithConv (H →ₐ[E] E)) :
    (D.conj g).IsEssentiallyTempered ι ↔ D.IsEssentiallyTempered ι :=
  ⟨fun h ↦ by simpa [← conj_mul] using h.conj g⁻¹, fun h ↦ h.conj g⟩

/-- A central twist of an essentially tempered parameter is essentially tempered: central points
act trivially in the adjoint representation, so twisting `ψ` does not change `Ad ∘ ψ|_W`. -/
theorem IsEssentiallyTempered.centralTwist (h : D.IsEssentiallyTempered ι)
    (z : W →* HopfAlgebra.center E H E) (hz : IsOpen (z.ker : Set W)) :
    (D.centralTwist z hz).IsEssentiallyTempered ι := by
  obtain ⟨ψ, χ, hχ, hψ, rfl, hb⟩ := h
  refine ⟨ψ.centralTwist z, χ, hχ, _, centralTwist_ofArthurHom ψ χ hχ hψ z hz, ?_⟩
  convert hb using 1
  refine MonoidHom.ext fun w ↦ ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ArthurHom.weil_centralTwist_apply, map_mul,
    Derivation.basePointsRepresentation_eq_one_of_isCentralPoint
      (HopfAlgebra.mem_center.1 (z w).property), one_mul]

/-- **Essential temperedness is insensitive to central twists**: twisting the homomorphism of a
parameter by a homomorphism with open kernel to the centre of the group does not change whether
the parameter is essentially tempered. -/
@[simp]
theorem isEssentiallyTempered_centralTwist_iff (z : W →* HopfAlgebra.center E H E)
    (hz : IsOpen (z.ker : Set W)) :
    (D.centralTwist z hz).IsEssentiallyTempered ι ↔ D.IsEssentiallyTempered ι := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.centralTwist z hz⟩
  simpa using h.centralTwist z⁻¹ (MonoidHom.ker_inv z ▸ hz)

/-- For a parameter without monodromy, essential temperedness at `ι` says that `Ad ∘ φ` is bounded
at `ι`. No finiteness of the inertia image is assumed. The square root `χ` exists if `E` is
algebraically closed and `q ≠ 0`, by `TauCeti.WeilDeligneParameter.exists_sq_eq_omega`. -/
theorem isEssentiallyTempered_iff_of_N_eq_zero (hN : D.N = 0) (χ : W →* Eˣ)
    (hχ : ∀ w, (χ w : E) ^ 2 = (q : E) ^ (deg w).toAdd) :
    D.IsEssentiallyTempered ι ↔ Representation.IsIotaBounded ι D.adjointComp.r := by
  have := ι.charZero
  have hr : D.adjointComp.r = (Comodule.basePointsRepresentation (H := H)
      (Module.Dual E (Bialgebra.CotangentSpace E H))).comp D.φ :=
    MonoidHom.ext D.adjointComp_r_apply
  rw [hr]
  refine ⟨?_, fun h ↦ ⟨_, χ, hχ, _, eq_ofArthurHom_ofWeil χ hχ hN, by simpa using h⟩⟩
  rintro ⟨ψ, χ, hχ, hψ, rfl, hb⟩
  rw [ofArthurHom_N, ψ.nilpotent_eq_zero_iff] at hN
  have hφ : ψ.langlandsHom χ = ψ.weil := by
    rw [hN, ArthurHom.langlandsHom_ofWeil, ArthurHom.weil_ofWeil]
  rwa [ofArthurHom_φ, hφ]

/-- **The weights of an essentially tempered parameter.** Let `q ≠ 1` and let `Φ` be a geometric
Frobenius lift. If `(φ, N)` is essentially tempered at `ι`, then the `ι`-weight parts of `Ad(φ(Φ))`
are a monodromy grading of `ad N` centred at `0`. -/
theorem IsEssentiallyTempered.isMonodromyGrading [IsAlgClosed E] (h : D.IsEssentiallyTempered ι)
    (hq : q ≠ 1) (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    D.adjointComp.N.IsMonodromyGrading 0
      fun k ↦ iotaWeightPart ι q k (D.adjointComp.r Φ) := by
  obtain ⟨ψ, χ, hχ, hψ, rfl, hb⟩ := h
  rw [adjointComp_def]
  exact isMonodromyGrading_ofArthurHom _ hq hΦ hb

/-- **Weight parts of an essentially tempered parameter are stable.** Let `(φ, N)` be essentially
tempered at `ι`, let `q ≠ 1`, and let `Φ` be a geometric Frobenius lift. Then the `ι`-weight parts
of `Ad(φ(Φ))` at the integers are stable under `Ad ∘ φ`. The inertia image can be infinite. -/
theorem IsEssentiallyTempered.iotaWeightPart_le_comap [IsAlgClosed E]
    (h : D.IsEssentiallyTempered ι) (hq : q ≠ 1) (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (k : ℤ) (w : W) :
    iotaWeightPart ι q k (D.adjointComp.r Φ) ≤
      (iotaWeightPart ι q k (D.adjointComp.r Φ)).comap (D.adjointComp.r w) := by
  -- The `ι`-weight parts are the weight spaces of a cocharacter that commutes with `φ`.
  obtain ⟨ψ, χ, hχ, hψ, rfl, hb⟩ := h
  rw [adjointComp_def, ← cocharacterWeightSpace_eq_iotaWeightPart_ofArthurHom _ hq hΦ hb,
    algebraicComp_r, ofArthurHom_φ]
  exact fun _ hv ↦ ψ.mapsTo_basePointsRepresentation_langlandsHom_cocharacterWeightSpace χ w _ hv

end Definition

variable [SeparatelyContinuousMul W] [Algebra.FiniteType E H] [IsAlgClosed E]

/-- **A criterion for essential temperedness.** Let `1 < q`, let `Φ` be a geometric Frobenius lift,
and let `(φ, N)` be a parameter such that `Ad ∘ φ` is Frobenius semisimple with finite inertia
image. If the `ι`-weight parts of `Ad(φ(Φ))` are a monodromy grading of `ad N` centred at `0`, then
`(φ, N)` is essentially tempered at `ι`. -/
theorem isEssentiallyTempered_of_isMonodromyGrading (hq : 1 < q)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) (hI : (D.adjointComp.r '' (deg.ker : Set W)).Finite)
    (hs : D.adjointComp.IsFrobeniusSemisimple)
    (h : D.adjointComp.N.IsMonodromyGrading 0
      fun k ↦ iotaWeightPart ι q k (D.adjointComp.r Φ)) : D.IsEssentiallyTempered ι := by
  have := ι.charZero
  have hqE : (q : E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨χ, hχ⟩ := WeilDeligneParameter.exists_sq_eq_omega deg hqE (IsAlgClosed.isSquare _)
  rw [WeilDeligneParameter.sq_eq_omega_iff] at hχ
  obtain ⟨ψ, hψ, rfl⟩ : ∃ (ψ : ArthurHom W H) (hψ : IsOpen ((ψ.langlandsHom χ).ker : Set W)),
      D = ofArthurHom ψ χ hχ hψ := by
    by_cases hN : D.N = 0
    · exact ⟨_, _, eq_ofArthurHom_ofWeil χ hχ hN⟩
    obtain ⟨h, e, t, hh⟩ := exists_isSl2Triple_of_isMonodromyGrading h
      (mem_iotaWeightPart_neg_two_of_apply_eq_inv_smul hq.ne'
        (D.adjointComp.r.apply_bijective Φ).injective
        (by rw [D.adjointComp_r_apply_symm_N, hΦ, toAdd_ofAdd, zpow_neg_one])) hN
    exact exists_eq_ofArthurHom_of_isSl2Triple t (fun w ↦ hh w
      (Representation.iotaWeightPart_apply_le_comap_of_finite_image_ker hI (IsAlgClosed.splits _)
        w q _)) χ hχ
  rw [adjointComp_def] at hI hs h
  exact ⟨ψ, χ, hχ, hψ, rfl,
    isIotaBounded_of_isMonodromyGrading_ofArthurHom _ hI hq.ne' hΦ hs h⟩

/-- **Essential temperedness in terms of weights.** Let `1 < q`, let `Φ` be a geometric Frobenius
lift, and let `(φ, N)` be a parameter such that `Ad ∘ φ` is Frobenius semisimple with finite inertia
image. It is essentially tempered at `ι` exactly when the `ι`-weight parts of `Ad(φ(Φ))` are a
monodromy grading of `ad N` centred at `0`. -/
theorem isEssentiallyTempered_iff_isMonodromyGrading (hq : 1 < q)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) (hI : (D.adjointComp.r '' (deg.ker : Set W)).Finite)
    (hs : D.adjointComp.IsFrobeniusSemisimple) :
    D.IsEssentiallyTempered ι ↔ D.adjointComp.N.IsMonodromyGrading 0
      fun k ↦ iotaWeightPart ι q k (D.adjointComp.r Φ) :=
  ⟨fun h ↦ h.isMonodromyGrading hq.ne' hΦ,
    isEssentiallyTempered_of_isMonodromyGrading hq hΦ hI hs⟩

/-- **Purity in the sense of Weil numbers implies essential temperedness at every embedding.** Let
`(φ, N)` be a parameter such that `Ad ∘ φ` is Frobenius semisimple with finite inertia image, and
suppose that there is a geometric Frobenius lift `Φ`. If the adjoint composite is pure of weight
`0`, for instance if `(φ, N)` is pure, then `(φ, N)` is essentially tempered at every `ι`. The
hypothesis `q ≠ 0` only matters if the Lie algebra is zero. -/
theorem isEssentiallyTempered_of_isPure_adjointComp [Algebra ℚ E] (h : D.adjointComp.IsPure 0)
    (hq : q ≠ 0) (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (hI : (D.adjointComp.r '' (deg.ker : Set W)).Finite)
    (hs : D.adjointComp.IsFrobeniusSemisimple) (ι : E →+* ℂ) : D.IsEssentiallyTempered ι := by
  rcases subsingleton_or_nontrivial (Module.Dual E (Bialgebra.CotangentSpace E H)) with _ | _
  · -- If the Lie algebra is zero, there is no monodromy, and the adjoint representation is bounded.
    have := ι.charZero
    obtain ⟨χ, hχ⟩ := WeilDeligneParameter.exists_sq_eq_omega (E := E) deg (Nat.cast_ne_zero.2 hq)
      (IsAlgClosed.isSquare _)
    rw [WeilDeligneParameter.sq_eq_omega_iff] at hχ
    exact (isEssentiallyTempered_iff_of_N_eq_zero (Derivation.cotangentDualLieEquiv.symm.injective
      (Subsingleton.elim _ _)) χ hχ).2 <|
        Representation.isIotaBounded_iff.2 fun ξ v ↦ ⟨0, by simp [Subsingleton.elim v 0]⟩
  have hgr := h.isMonodromyGrading hΦ
  refine isEssentiallyTempered_of_isMonodromyGrading (h.one_lt hΦ) hΦ hI hs ?_
  rwa [((iSupIndep_iotaWeightPart.comp Int.cast_injective).le_iff_eq_of_iSup_eq_top
    hgr.isInternal.submodule_iSup_eq_top).1 fun k ↦
      weightPart_le_iotaWeightPart (ι := ι) (IsAlgClosed.splits _) k] at hgr

variable {J : HopfIdeal E H} {ι' : E →+* ℂ}

/-- **Uniqueness of the essentially tempered completion.** Let `q ≠ 1`, and suppose that there is a
geometric Frobenius lift `Φ`. Then two essentially tempered parameters `(φ, N)` and `(φ, N')` with
the same `φ` are conjugate by a point of the group. The point can be taken in any closed subgroup
with the full Lie algebra, such as the dual group in an L-group. The homomorphism `φ` need not be
semisimple, and the parameters can be essentially tempered at different embeddings. -/
theorem IsEssentiallyTempered.exists_conj_eq (h : D.IsEssentiallyTempered ι)
    (h' : D'.IsEssentiallyTempered ι') (hφ : D'.φ = D.φ) (hq : q ≠ 1)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) (hJ : J.lieSubalgebra (B := E) = ⊤) :
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup H J (CommAlgCat.of E E), D.conj g = D' :=
  exists_conj_eq_of_isMonodromyGrading_iotaWeightPart_of_le_comap ι ι' hq
    (h.isMonodromyGrading hq hΦ) (h'.isMonodromyGrading hq hΦ) hφ
    (h.iotaWeightPart_le_comap hq hΦ) (h'.iotaWeightPart_le_comap hq hΦ) hΦ hJ

/-- **An essentially tempered parameter is determined by its homomorphism.** Let `q ≠ 1`, and
suppose that there is a geometric Frobenius lift `Φ`. Then two parameters that are essentially
tempered, possibly at different embeddings, are conjugate by a point of a closed subgroup with the
full Lie algebra exactly when their homomorphisms are. -/
theorem IsEssentiallyTempered.exists_conj_eq_iff (h : D.IsEssentiallyTempered ι)
    (h' : D'.IsEssentiallyTempered ι') (hq : q ≠ 1) (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (hJ : J.lieSubalgebra (B := E) = ⊤) :
    (∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup H J (CommAlgCat.of E E), D.conj g = D') ↔
      ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup H J (CommAlgCat.of E E),
        ∀ w, D'.φ w = g * D.φ w * g⁻¹ :=
  exists_conj_eq_iff_of_forall_conj fun g _ hφ ↦ (h.conj g).exists_conj_eq h' hφ hq hΦ hJ

end TauCeti.GroupWeilDeligneParameter
