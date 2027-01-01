/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.IdempotentComplete
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Laurent.CompanionPencil
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Laurent.Approximation

/-!
# The inner bundle of a polynomial clutching function

Let `E` be a complex vector bundle over a space `X` over which idempotent endomorphisms of bundles
split, for instance a compact Hausdorff space (`TauCeti.FiniteRankAtlas.isIdempotentComplete`). Let
`p` be a polynomial of degree at most `d` whose coefficients are endomorphisms of `E`, and suppose
that its value `p(z)` is invertible for all `z` in the unit circle. The companion pencil of `p` is
then an invertible linear pencil on `E^(d + 1)`, and its inner spectral subbundle
`V_d(p) = TauCeti.FiniteRankAtlas.companionPencilInner` is a bundle over `X`. Its rank counts the
zeros of `det p(z)` in the open unit disc, with multiplicity, and it is the analogue of the winding
number of a clutching function.

The bundle `V_d(p)` is compatible with isomorphisms, pullbacks and split extensions of pairs
`(E, p)`. It depends on `d` and `p` in the following way:

* `V₀(p) = 0`, `V_{d + 1}(p) ≅ V_d(p)` if `p` has degree at most `d`, and
  `V_{d + 1}(X p) ≅ E ⊕ V_d(p)`. For `d = 0` the companion pencil is constant in `z`. In the other
  two cases it becomes block triangular when one row and one column are split off.
* If `X` is compact and regular, and `p₀(z)` and `p₁(z)` are homotopic through automorphisms, then
  `V_n(Xᵐ p₀) ≅ V_n(Xᵐ p₁)` for some `m` and all large `n`. Indeed, the homotopy can be replaced by
  a Laurent polynomial over `X × [0, 1]` with the given ends. Multiplied by `zᵐ` it becomes a
  polynomial `q`, and `V_n(q)` is a bundle over `X × [0, 1]` that restricts to the two bundles at
  the ends.

## Main definitions

* `TauCeti.FiniteRankAtlas.companionPencilInner`: the bundle `V_d(p)`.
* `TauCeti.FiniteRankAtlas.companionPencilInnerRetract`: its inclusion into `E^(d + 1)` and the
  projection onto it.
* `TauCeti.FiniteRankAtlas.companionPencilInnerIsoOfIso`,
  `TauCeti.FiniteRankAtlas.companionPencilInnerPullbackIso`: compatibility with isomorphisms and
  pullbacks.

## Main results

* `TauCeti.FiniteRankAtlas.nonempty_companionPencilInner_iso_biprod_of_splitting`: additivity.
* `TauCeti.FiniteRankAtlas.isZero_companionPencilInner_zero`,
  `TauCeti.FiniteRankAtlas.nonempty_companionPencilInner_succ_iso`,
  `TauCeti.FiniteRankAtlas.nonempty_companionPencilInner_X_mul_iso`: change of the degree bound and
  multiplication by the variable.
* `TauCeti.FiniteRankAtlas.exists_nonempty_companionPencilInner_X_pow_mul_iso`: homotopy invariance
  over a compact regular space, after multiplication by a power of the variable.

## Implementation notes

Pulling a bundle back along `g` and then along `f` is literally pulling it back along `g ∘ f`
(`TauCeti.FiniteRankAtlas.pullback_comp`), and the fibre of a pullback over `x` is that of the
bundle over the image of `x`, after unfolding `TauCeti.FiniteRankAtlas.pullback`. So the same
bundle can be written as an iterated pullback in different ways. Lemmas about one form are then
applied to another by unification, in proof terms, because `rw` does not see that the two agree.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta Math. 112
  (1964), 229–247, §§5–6.
* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §2.1.
-/

public section

open CategoryTheory CategoryTheory.Limits Polynomial

namespace TauCeti.FiniteRankAtlas

universe u w

variable {X : Type u} [TopologicalSpace X] {E E' : FiniteRankAtlas ℂ X} {d : ℕ}
  {b : Bicone fun _ : Fin (d + 1) ↦ E} {b' : Bicone fun _ : Fin (d + 1) ↦ E'}
  {c : Bicone fun _ : Fin (d + 2) ↦ E}

/-- The coefficients of an invertible companion pencil form an invertible linear pencil. -/
private theorem isIso_linearPencilHom_of_companionPencilHom (hb : b.IsBilimit) (p : (End E)[X])
    [IsIso (companionPencilHom hb p)] :
    IsIso (linearPencilHom (-(hb.endRingEquivMatrix.symm (superdiagonalShift (d + 1))).asHom)
      (hb.endRingEquivMatrix.symm (companionPencil d p 0)).asHom) := by
  rwa [← companionPencilHom_eq_linearPencilHom]

section IdempotentComplete

variable [IsIdempotentComplete (FiniteRankAtlas ℂ X)]

/-- **The inner bundle** `V_d(p)` of a polynomial `p` with coefficients endomorphisms of `E`, whose
companion pencil on the sum `b.pt` of `d + 1` copies of `E` is invertible: the inner spectral
subbundle of the companion pencil. If `p` has degree at most `d`, the hypothesis means that `p(z)`
is invertible (`TauCeti.FiniteRankAtlas.isIso_companionPencilHom_iff`). -/
noncomputable def companionPencilInner (hb : b.IsBilimit) (p : (End E)[X])
    [IsIso (companionPencilHom hb p)] : FiniteRankAtlas ℂ X :=
  haveI := isIso_linearPencilHom_of_companionPencilHom hb p
  linearPencilInner (-(hb.endRingEquivMatrix.symm (superdiagonalShift (d + 1))).asHom)
    (hb.endRingEquivMatrix.symm (companionPencil d p 0)).asHom

/-- The inner bundle of a polynomial is the inner spectral subbundle of its companion pencil,
written as a linear pencil as in `TauCeti.FiniteRankAtlas.companionPencilHom_eq_linearPencilHom`. -/
theorem companionPencilInner_eq_linearPencilInner (hb : b.IsBilimit) (p : (End E)[X])
    [IsIso (companionPencilHom hb p)]
    [IsIso (linearPencilHom (-(hb.endRingEquivMatrix.symm (superdiagonalShift (d + 1))).asHom)
      (hb.endRingEquivMatrix.symm (companionPencil d p 0)).asHom)] :
    companionPencilInner hb p =
      linearPencilInner (-(hb.endRingEquivMatrix.symm (superdiagonalShift (d + 1))).asHom)
        (hb.endRingEquivMatrix.symm (companionPencil d p 0)).asHom := by
  rw [companionPencilInner]

/-- The inclusion of the inner bundle of a polynomial into the sum `b.pt` of `d + 1` copies of `E`,
and the projection onto it. -/
noncomputable def companionPencilInnerRetract (hb : b.IsBilimit) (p : (End E)[X])
    [IsIso (companionPencilHom hb p)] : Retract (companionPencilInner hb p) b.pt :=
  haveI := isIso_linearPencilHom_of_companionPencilHom hb p
  spectralRetract _

/-- The projection onto the inner bundle of a polynomial, followed by the inclusion, is the spectral
projector that defines the inner spectral subbundle of the companion pencil. -/
theorem companionPencilInnerRetract_r_i (hb : b.IsBilimit) (p : (End E)[X])
    [IsIso (companionPencilHom hb p)]
    [IsIso (linearPencilHom (-(hb.endRingEquivMatrix.symm (superdiagonalShift (d + 1))).asHom)
      (hb.endRingEquivMatrix.symm (companionPencil d p 0)).asHom)] :
    (companionPencilInnerRetract hb p).r ≫ (companionPencilInnerRetract hb p).i =
      spectralProjector
        (pencilOperator (-(hb.endRingEquivMatrix.symm (superdiagonalShift (d + 1))).asHom)
          (hb.endRingEquivMatrix.symm (companionPencil d p 0)).asHom)
        {w | 1 / 2 < w.re} (spectrumAvoids_pencilOperator _ _) :=
  -- By definition the retract is that of the inner spectral subbundle of the pencil.
  spectralRetract_r_i _

omit [IsIdempotentComplete (FiniteRankAtlas ℂ X)] in
/-- A sum of copies of a bundle map that intertwines the coefficients of `p` and `p'` intertwines
both coefficients of their companion pencils. -/
private theorem companionPencil_coeff_comp (hb : b.IsBilimit) (hb' : b'.IsBilimit) {g : E ⟶ E'}
    {G : b.pt ⟶ b'.pt} (hG : ∀ i, b.ι i ≫ G = g ≫ b'.ι i) {p : (End E)[X]} {p' : (End E')[X]}
    (hp : ∀ k, (p.coeff k).asHom ≫ g = g ≫ (p'.coeff k).asHom) :
    (-(hb.endRingEquivMatrix.symm (superdiagonalShift (d + 1))).asHom) ≫ G =
        G ≫ (-(hb'.endRingEquivMatrix.symm (superdiagonalShift (d + 1))).asHom) ∧
      (hb.endRingEquivMatrix.symm (companionPencil d p 0)).asHom ≫ G =
        G ≫ (hb'.endRingEquivMatrix.symm (companionPencil d p' 0)).asHom :=
  linearPencilHom_comp_pullbackMap_eq_iff.1 (by
    rw [← companionPencilHom_eq_linearPencilHom, ← companionPencilHom_eq_linearPencilHom]
    exact companionPencilHom_comp_pullbackMap hb hb' hG hp)

/-- An isomorphism that intertwines the coefficients of two polynomials identifies their inner
bundles. In particular, the inner bundle does not depend on the choice of the biproduct. -/
noncomputable def companionPencilInnerIsoOfIso (hb : b.IsBilimit) (hb' : b'.IsBilimit) (e : E ≅ E')
    {p : (End E)[X]} {p' : (End E')[X]} [IsIso (companionPencilHom hb p)]
    [IsIso (companionPencilHom hb' p')]
    (hp : ∀ k, (p.coeff k).asHom ≫ e.hom = e.hom ≫ (p'.coeff k).asHom) :
    companionPencilInner hb p ≅ companionPencilInner hb' p' :=
  haveI := isIso_linearPencilHom_of_companionPencilHom hb p
  haveI := isIso_linearPencilHom_of_companionPencilHom hb' p'
  have h := companionPencil_coeff_comp hb hb' (G := (hb.mapIso hb' fun _ ↦ e).hom) (by simp) hp
  linearPencilInnerIsoOfIso (hb.mapIso hb' fun _ ↦ e) (hb.mapIso hb' fun _ ↦ e) h.1 h.2

/-- The isomorphism of inner bundles is the restriction of the sum of copies of the isomorphism of
the bundles. -/
@[reassoc (attr := simp)]
theorem companionPencilInnerIsoOfIso_hom_i (hb : b.IsBilimit) (hb' : b'.IsBilimit) (e : E ≅ E')
    {p : (End E)[X]} {p' : (End E')[X]} [IsIso (companionPencilHom hb p)]
    [IsIso (companionPencilHom hb' p')]
    (hp : ∀ k, (p.coeff k).asHom ≫ e.hom = e.hom ≫ (p'.coeff k).asHom) :
    (companionPencilInnerIsoOfIso hb hb' e hp).hom ≫ (companionPencilInnerRetract hb' p').i =
      (companionPencilInnerRetract hb p).i ≫ (hb.mapIso hb' fun _ ↦ e).hom :=
  haveI := isIso_linearPencilHom_of_companionPencilHom hb p
  haveI := isIso_linearPencilHom_of_companionPencilHom hb' p'
  -- By definition the isomorphism and the retracts are those of inner spectral subbundles.
  linearPencilInnerIsoOfIso_hom_i _ _ _ _

/-- The isomorphism of inner bundles is compatible with the projections onto them. -/
@[reassoc (attr := simp)]
theorem companionPencilInnerRetract_r_companionPencilInnerIsoOfIso_hom (hb : b.IsBilimit)
    (hb' : b'.IsBilimit) (e : E ≅ E') {p : (End E)[X]} {p' : (End E')[X]}
    [IsIso (companionPencilHom hb p)] [IsIso (companionPencilHom hb' p')]
    (hp : ∀ k, (p.coeff k).asHom ≫ e.hom = e.hom ≫ (p'.coeff k).asHom) :
    (companionPencilInnerRetract hb p).r ≫ (companionPencilInnerIsoOfIso hb hb' e hp).hom =
      (hb.mapIso hb' fun _ ↦ e).hom ≫ (companionPencilInnerRetract hb' p').r :=
  haveI := isIso_linearPencilHom_of_companionPencilHom hb p
  haveI := isIso_linearPencilHom_of_companionPencilHom hb' p'
  -- By definition the isomorphism and the retracts are those of inner spectral subbundles.
  spectralRetract_r_linearPencilInnerIsoOfIso_hom _ _ _ _

/-- **Additivity of the inner bundle.** If the maps of a split short complex of bundles intertwine
the coefficients of three polynomials, the inner bundle of the middle polynomial is the direct sum
of those of the outer ones. -/
theorem nonempty_companionPencilInner_iso_biprod_of_splitting
    {S : ShortComplex (FiniteRankAtlas ℂ X)} (s : S.Splitting)
    {b₁ : Bicone fun _ : Fin (d + 1) ↦ S.X₁} {b₂ : Bicone fun _ : Fin (d + 1) ↦ S.X₂}
    {b₃ : Bicone fun _ : Fin (d + 1) ↦ S.X₃} (h₁ : b₁.IsBilimit) (h₂ : b₂.IsBilimit)
    (h₃ : b₃.IsBilimit) {p₁ : (End S.X₁)[X]} {p₂ : (End S.X₂)[X]} {p₃ : (End S.X₃)[X]}
    [IsIso (companionPencilHom h₁ p₁)] [IsIso (companionPencilHom h₂ p₂)]
    [IsIso (companionPencilHom h₃ p₃)]
    (hf : ∀ k, (p₁.coeff k).asHom ≫ S.f = S.f ≫ (p₂.coeff k).asHom)
    (hg : ∀ k, (p₂.coeff k).asHom ≫ S.g = S.g ≫ (p₃.coeff k).asHom) :
    Nonempty (companionPencilInner h₂ p₂ ≅
      companionPencilInner h₁ p₁ ⊞ companionPencilInner h₃ p₃) := by
  have := isIso_linearPencilHom_of_companionPencilHom h₁ p₁
  have := isIso_linearPencilHom_of_companionPencilHom h₂ p₂
  have := isIso_linearPencilHom_of_companionPencilHom h₃ p₃
  have hF := companionPencil_coeff_comp h₁ h₂ (G := ∑ j, b₁.π j ≫ S.f ≫ b₂.ι j)
    (by classical simp [Preadditive.comp_sum, b₁.ι_π_assoc, ite_comp]) hf
  have hG := companionPencil_coeff_comp h₂ h₃ (G := ∑ j, b₂.π j ≫ S.g ≫ b₃.ι j)
    (by classical simp [Preadditive.comp_sum, b₂.ι_π_assoc, ite_comp]) hg
  exact nonempty_linearPencilInner_iso_biprod_of_splitting
    (ShortComplex.Splitting.ofBicone (fun _ ↦ s) h₁ h₂ h₃) hF.1 hF.2 hG.1 hG.2

omit [IsIdempotentComplete (FiniteRankAtlas ℂ X)] in
/-- The pullback of an invertible companion pencil is invertible. -/
instance isIso_companionPencilHom_map_pullbackEnd {Y : Type w} [TopologicalSpace Y] (h : C(Y, X))
    (hb : b.IsBilimit) (p : (End E)[X]) [IsIso (companionPencilHom hb p)] :
    IsIso (companionPencilHom (pullbackBiconeIsBilimit h hb) (p.map (pullbackEnd E h))) := by
  rw [← pullbackMap_companionPencilHom]
  -- The goal is about a map between pullbacks along `fst` of pullbacks along `h`, which are
  -- literally pullbacks along `h × id` of pullbacks along `fst`.
  exact isIso_pullbackMap _ _

/-- The inner bundle of the polynomial with pulled-back coefficients is the pullback of the inner
bundle. -/
noncomputable def companionPencilInnerPullbackIso {Y : Type w} [TopologicalSpace Y]
    [IsIdempotentComplete (FiniteRankAtlas ℂ Y)] (h : C(Y, X)) (hb : b.IsBilimit) (p : (End E)[X])
    [IsIso (companionPencilHom hb p)] :
    companionPencilInner (pullbackBiconeIsBilimit h hb) (p.map (pullbackEnd E h)) ≅
      (companionPencilInner hb p).pullback h :=
  haveI := isIso_linearPencilHom_of_companionPencilHom hb p
  haveI := isIso_linearPencilHom_of_companionPencilHom (pullbackBiconeIsBilimit h hb)
    (p.map (pullbackEnd E h))
  -- The pencils are maps between pullbacks along `fst` of pullbacks along `h`, which are literally
  -- pullbacks along `h × id` of pullbacks along `fst`. The equations between them are composed as
  -- terms because they are stated for different ones of these forms.
  have H := linearPencilHom_inj.1 <| (pullbackMap_linearPencilHom h _ _).symm.trans <| by
    rw [← companionPencilHom_eq_linearPencilHom hb p]
    exact (pullbackMap_companionPencilHom hb h p).trans (companionPencilHom_eq_linearPencilHom _ _)
  linearPencilInnerIsoOfIso (.refl _) (.refl _)
    (by rw [Iso.refl_hom, Category.comp_id, Category.id_comp]; exact H.1.symm)
    (by rw [Iso.refl_hom, Category.comp_id, Category.id_comp]; exact H.2.symm)
    ≪≫ linearPencilInnerPullbackIso h _ _

/-- The comparison with the pullback is compatible with the inclusions into the pullback of
`b.pt`. -/
@[reassoc (attr := simp)]
theorem companionPencilInnerPullbackIso_hom_pullbackMap_i {Y : Type w} [TopologicalSpace Y]
    [IsIdempotentComplete (FiniteRankAtlas ℂ Y)] (h : C(Y, X)) (hb : b.IsBilimit) (p : (End E)[X])
    [IsIso (companionPencilHom hb p)] :
    (companionPencilInnerPullbackIso h hb p).hom ≫
        pullbackMap h (companionPencilInnerRetract hb p).i =
      (companionPencilInnerRetract (pullbackBiconeIsBilimit h hb) (p.map (pullbackEnd E h))).i := by
  have := isIso_linearPencilHom_of_companionPencilHom hb p
  have := isIso_linearPencilHom_of_companionPencilHom (pullbackBiconeIsBilimit h hb)
    (p.map (pullbackEnd E h))
  -- By definition the comparison is a composite of comparisons for inner spectral subbundles. The
  -- inner bundles are such subbundles only after unfolding, so the lemmas are applied as terms.
  exact (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (linearPencilInnerPullbackIso_hom_pullbackMap_i h _ _)).trans <|
      (linearPencilInnerIsoOfIso_hom_i _ _ _ _).trans (Category.comp_id _)

/-- The comparison with the pullback is compatible with the projections from the pullback of
`b.pt`. -/
@[reassoc (attr := simp)]
theorem companionPencilInnerRetract_r_companionPencilInnerPullbackIso_hom {Y : Type w}
    [TopologicalSpace Y] [IsIdempotentComplete (FiniteRankAtlas ℂ Y)] (h : C(Y, X))
    (hb : b.IsBilimit) (p : (End E)[X]) [IsIso (companionPencilHom hb p)] :
    (companionPencilInnerRetract (pullbackBiconeIsBilimit h hb) (p.map (pullbackEnd E h))).r ≫
        (companionPencilInnerPullbackIso h hb p).hom =
      pullbackMap h (companionPencilInnerRetract hb p).r := by
  have := isIso_linearPencilHom_of_companionPencilHom hb p
  have := isIso_linearPencilHom_of_companionPencilHom (pullbackBiconeIsBilimit h hb)
    (p.map (pullbackEnd E h))
  -- As in `companionPencilInnerPullbackIso_hom_pullbackMap_i`, the lemmas are applied as terms.
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) ((spectralRetract_r_linearPencilInnerIsoOfIso_hom _ _ _ _).trans
      (Category.id_comp _))).trans (spectralRetract_r_linearPencilInnerPullbackIso_hom h _ _)

/-- If a companion pencil with `d + 2` blocks has a single nonzero entry in the column `q`, in the
row `r`, and is the companion pencil of `p` without this row and column, then its inner bundle is
the sum of those of the entry and of `p`. -/
private theorem nonempty_companionPencilInner_iso_biprod_of_succAbove (hc : c.IsBilimit)
    (hb : b.IsBilimit) {P p : (End E)[X]} (r q : Fin (d + 2))
    [IsIso (companionPencilHom hc P)] [IsIso (companionPencilHom hb p)] {a₁ b₁ : E ⟶ E}
    [IsIso (linearPencilHom a₁ b₁)]
    (ha : a₁ = -(superdiagonalShift (d + 2) r q : End E).asHom)
    (hb₁ : b₁ = (companionPencil (d + 1) P 0 r q).asHom)
    (hN : ∀ i, superdiagonalShift (d + 2) (r.succAbove i) q = (0 : End E))
    (hB : ∀ i, companionPencil (d + 1) P 0 (r.succAbove i) q = 0)
    (hN' : (superdiagonalShift (d + 2)).submatrix r.succAbove q.succAbove =
      (superdiagonalShift (d + 1) : Matrix _ _ (End E)))
    (hB' : (companionPencil (d + 1) P 0).submatrix r.succAbove q.succAbove =
      companionPencil d p 0) :
    Nonempty (companionPencilInner hc P ≅ linearPencilInner a₁ b₁ ⊞ companionPencilInner hb p) := by
  have := isIso_linearPencilHom_of_companionPencilHom hc P
  have := isIso_linearPencilHom_of_companionPencilHom hb p
  have H {A : Matrix (Fin (d + 2)) (Fin (d + 2)) (End E)} (hA : ∀ i, A (r.succAbove i) q = 0) :
      ∀ i ≠ r, A i q = 0 :=
    (Fin.forall_iff_succAbove r).2 ⟨fun h ↦ absurd rfl h, fun i _ ↦ hA i⟩
  refine nonempty_linearPencilInner_iso_biprod_of_splitting
    (ShortComplex.Splitting.ofSuccAbove hc q hb) (f := c.ι r)
    (g := ∑ i, c.π (r.succAbove i) ≫ b.ι i) ?_ ?_ ?_ ?_
  · rw [Preadditive.comp_neg, hc.ι_endRingEquivMatrix_symm_asHom_of_forall_ne (H hN), ha,
      Preadditive.neg_comp]
  · rw [hc.ι_endRingEquivMatrix_symm_asHom_of_forall_ne (H hB), hb₁]
  · rw [Preadditive.neg_comp, Preadditive.comp_neg,
      hc.endRingEquivMatrix_symm_asHom_comp_sum_succAbove hb hN, hN']
  · rw [hc.endRingEquivMatrix_symm_asHom_comp_sum_succAbove hb hB, hB']

/-- **Change of the degree bound.** If `p` has degree at most `d`, then `V_{d + 1}(p) ≅ V_d(p)`. -/
theorem nonempty_companionPencilInner_succ_iso (hc : c.IsBilimit) (hb : b.IsBilimit)
    {p : (End E)[X]} (hp : p.natDegree ≤ d) [IsIso (companionPencilHom hc p)]
    [IsIso (companionPencilHom hb p)] :
    Nonempty (companionPencilInner hc p ≅ companionPencilInner hb p) := by
  have : IsIso (linearPencilHom (0 : E ⟶ E) (𝟙 E)) := by
    simpa [linearPencilHom_def] using (inferInstance : IsIso (𝟙 (E.pullback _)))
  obtain ⟨e⟩ := nonempty_companionPencilInner_iso_biprod_of_succAbove hc hb (P := p) (p := p) 0 0
    (a₁ := 0) (b₁ := 𝟙 E) (by simp [superdiagonalShift_apply])
    (by rw [← Fin.castSucc_zero, companionPencil_castSucc_apply]; simp)
    (fun i ↦ by simp [superdiagonalShift_apply])
    (companionPencil_succ_zero (coeff_eq_zero_of_natDegree_lt (by omega)) 0)
    (by ext i j : 2; simp [superdiagonalShift_apply])
    (companionPencil_submatrix_succ p 0)
  exact ⟨e ≪≫ (isoZeroBiprod (isZero_linearPencilInner_zero_left _)).symm⟩

/-- **Multiplication by the variable.** The inner bundle `V_{d + 1}(X p)` is the sum of `E` and
`V_d(p)`. -/
theorem nonempty_companionPencilInner_X_mul_iso (hc : c.IsBilimit) (hb : b.IsBilimit)
    {p : (End E)[X]} [IsIso (companionPencilHom hc (Polynomial.X * p))]
    [IsIso (companionPencilHom hb p)] :
    Nonempty (companionPencilInner hc (Polynomial.X * p) ≅ E ⊞ companionPencilInner hb p) := by
  have : IsIso (linearPencilHom (-𝟙 E) 0) := by
    simpa [linearPencilHom_def, pullbackMap_neg] using
      (inferInstance : IsIso (-(circlePowIso (E.pullback .fst) 1).hom))
  obtain ⟨e⟩ := nonempty_companionPencilInner_iso_biprod_of_succAbove hc hb
    (P := Polynomial.X * p) (p := p) (Fin.last d).castSucc (Fin.last _)
    (a₁ := -𝟙 E) (b₁ := 0) (by simp [superdiagonalShift_apply])
    (by simp)
    (fun i ↦ by
      induction i using Fin.lastCases with
      | last => simp [superdiagonalShift_apply]
      | cast i =>
        rw [superdiagonalShift_apply, Fin.succAbove_of_castSucc_lt _ _ (by simp)]
        simp [i.isLt.ne'])
    (companionPencil_X_mul_succAbove_last p 0)
    (by
      ext i j : 2
      rw [Fin.succAbove_last, Matrix.submatrix_apply, superdiagonalShift_apply,
        superdiagonalShift_apply]
      induction i using Fin.lastCases with
      | last =>
        simp [Fin.succAbove_of_le_castSucc, j.isLt.ne, (j.isLt.trans (Nat.lt_succ_self _)).ne]
      | cast i => simp)
    (by rw [Fin.succAbove_last, companionPencil_X_mul_submatrix])
  exact ⟨e ≪≫ biprod.mapIso (linearPencilInnerZeroRightIso _) (.refl _)⟩

/-- For the degree bound zero, the inner bundle `V₀(p)` of any polynomial is zero. -/
theorem isZero_companionPencilInner_zero {b : Bicone fun _ : Fin (0 + 1) ↦ E} (hb : b.IsBilimit)
    (p : (End E)[X]) [IsIso (companionPencilHom hb p)] : IsZero (companionPencilInner hb p) := by
  have h := isIso_linearPencilHom_of_companionPencilHom hb p
  have hN : (superdiagonalShift (0 + 1) : Matrix _ _ (End E)) = 0 := by
    ext i j
    simp [superdiagonalShift_apply]
  have : IsIso (linearPencilHom 0 (hb.endRingEquivMatrix.symm (companionPencil 0 p 0)).asHom) := by
    simpa [hN] using h
  exact (isZero_linearPencilInner_zero_left
    (hb.endRingEquivMatrix.symm (companionPencil 0 p 0)).asHom).of_iso
    (linearPencilInnerIsoOfIso (.refl _) (.refl _) (by simp [hN]) (by simp))

/-- If the coefficients of `q`, endomorphisms of the pullback of `E` to `X × T`, restrict over
`X × {t}` to those of `p`, then the inner bundle of `q` restricts to that of `p`. -/
private theorem nonempty_companionPencilInner_pullback_prodMk_iso {T : Type} [TopologicalSpace T]
    [IsIdempotentComplete (FiniteRankAtlas ℂ (X × T))]
    (hb : b.IsBilimit) {p : (End E)[X]} [IsIso (companionPencilHom hb p)]
    {q : (End (E.pullback (ContinuousMap.fst : C(X × T, X))))[X]}
    [IsIso (companionPencilHom (pullbackBiconeIsBilimit .fst hb) q)] (t : T)
    (h : ∀ k x, (q.coeff k).asHom.fiberMap (x, t) = (p.coeff k).asHom.fiberMap x) :
    Nonempty ((companionPencilInner (pullbackBiconeIsBilimit .fst hb) q).pullback
      (.prodMk (.id X) (.const X t)) ≅ companionPencilInner hb p) := by
  let i : C(X, X × T) := .prodMk (.id X) (.const X t)
  -- Pulling `E` back to `X × T` and then along `i` is pulling it back along the identity,
  -- literally by `pullback_comp`.
  let e : (E.pullback (ContinuousMap.fst : C(X × T, X))).pullback i ≅ E := pullbackIdIso E
  have he (x : X) : e.hom.fiberMap x = LinearMap.id := fiberMap_pullbackIdIso_hom E x
  have := isIso_companionPencilHom_map_pullbackEnd i (pullbackBiconeIsBilimit .fst hb) q
  refine ⟨(companionPencilInnerPullbackIso i _ q).symm ≪≫
    companionPencilInnerIsoOfIso (pullbackBiconeIsBilimit i (pullbackBiconeIsBilimit .fst hb)) hb e
      fun k ↦ hom_ext fun x ↦ ?_⟩
  rw [fiberMap_comp, fiberMap_comp, he, coeff_map, asHom_pullbackEnd]
  -- The fibres over `x` of the iterated pullbacks are that of `E` only after unfolding `pullback`.
  exact (LinearMap.id_comp _).trans
    (((fiberMap_pullbackMap i _ x).trans (h k x)).trans (LinearMap.comp_id _).symm)

end IdempotentComplete

/-- **Homotopy invariance of the inner bundle.** If `p₀(z)` and `p₁(z)` are homotopic through
automorphisms over a compact base, then there is an `m` such that `V_n(Xᵐ p₀) ≅ V_n(Xᵐ p₁)` for all
large `n`. -/
theorem exists_nonempty_companionPencilInner_X_pow_mul_iso [CompactSpace X] [RegularSpace X]
    {p₀ p₁ : (End E)[X]}
    {σ₀ σ₁ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ E.pullback ContinuousMap.fst}
    (h₀ : σ₀.hom = (polynomialEnd E p₀).asHom) (h₁ : σ₁.hom = (polynomialEnd E p₁).asHom)
    (h : σ₀.FiniteRankAtlasHomotopic σ₁) :
    ∃ m N : ℕ, ∀ n ≥ N, ∀ {b : Bicone fun _ : Fin (n + 1) ↦ E} (hb : b.IsBilimit)
      [IsIso (companionPencilHom hb (Polynomial.X ^ m * p₀))]
      [IsIso (companionPencilHom hb (Polynomial.X ^ m * p₁))],
      Nonempty (companionPencilInner hb (Polynomial.X ^ m * p₀) ≅
        companionPencilInner hb (Polynomial.X ^ m * p₁)) := by
  rw [asHom_polynomialEnd] at h₀ h₁
  obtain ⟨a, ha, ha'⟩ := exists_isIso_laurentHom_of_finiteRankAtlasHomotopic h₀ h₁ h
  obtain ⟨m, q, hq, hqa⟩ := exists_laurentHom_eq_circlePow_smul_polynomialEnd a
  have hq' : IsIso (polynomialEnd _ q).asHom := by
    have : (polynomialEnd _ q).asHom = laurentHom a ≫ (circlePowIso _ m).hom := by
      simp [hq, smul_smul, ← circlePow_add]
    rw [this]
    infer_instance
  refine ⟨m, q.natDegree, fun n hn {b} hb _ _ ↦ ?_⟩
  have := (isIso_companionPencilHom_iff (pullbackBiconeIsBilimit .fst hb) hn).2 hq'
  obtain ⟨e₀⟩ := nonempty_companionPencilInner_pullback_prodMk_iso hb (q := q)
    (p := Polynomial.X ^ m * p₀) 0 fun k x ↦ by
      rw [hqa, (ha' _ x).1, sum_single_asHom_apply_sub]
  obtain ⟨e₁⟩ := nonempty_companionPencilInner_pullback_prodMk_iso hb (q := q)
    (p := Polynomial.X ^ m * p₁) 1 fun k x ↦ by
      rw [hqa, (ha' _ x).2, sum_single_asHom_apply_sub]
  obtain ⟨e⟩ := nonempty_pullback_iso_pullback_of_homotopic
    (companionPencilInner (pullbackBiconeIsBilimit .fst hb) q)
    (f₀ := .prodMk (.id X) (.const X 0)) (f₁ := .prodMk (.id X) (.const X 1))
    ⟨{ toFun := fun y ↦ (y.2, y.1), map_zero_left := fun _ ↦ rfl, map_one_left := fun _ ↦ rfl }⟩
  exact ⟨e₀.symm ≪≫ e ≪≫ e₁⟩

end TauCeti.FiniteRankAtlas
