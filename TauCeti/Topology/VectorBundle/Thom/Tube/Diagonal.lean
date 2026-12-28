/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.DiagonalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological
public import TauCeti.Topology.VectorBundle.Thom.IntersectionPairing
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

/-!
# The Thom class of a tube around the diagonal

Let `X` be a closed connected topological manifold of dimension `n` with an orientation `oX`, and
let `Φ` be a tube around the diagonal `δ : X → X × X`: an open embedding of the total space of a
vector bundle over `X` restricting to `δ` on the zero section. A Thom class of the bundle extends by
zero to a class `D ∈ Hⁿ(X × X; ℤ)` (`TauCeti.tubeExtension`), the **diagonal class**. This file
proves that `D` computes intersection numbers: for `a, b ∈ Hₚ(X; ℤ)` with `n = 2p`,

`a · b = ε (-1)ᵖᵖ ⟨D, a × b⟩`,

where the sign `ε = ±1` is the evaluation of `D` on any slice `X × {x₀}`
(`TauCeti.exists_evalFundamentalClass_tubeExtension_diagonal`). The sign compares the orientation of
the bundle with that of `X`. It is not determined here, because the applications multiply `D` by the
same sign twice.

The proof uses two properties of `D`. A map `r : X × X → X` with `r ∘ δ = id`, such as either
projection, satisfies `⟨r^*α ⌣ D, z⟩ = ± ⟨α, i^! z⟩`, for the shriek map `i^!` of the tube
(`TauCeti.singularCupPairing_singularCohomologyMap_tubeExtension`). So `D` does not distinguish the
two projections, and `⟨D, (c ⌢ α) × b⟩ = (-1)ᵖⁿ ⟨α, b⟩ ⟨D, c × [x₀]⟩`
(`TauCeti.singularKronecker_tubeExtension_diagonal`). Second, the shriek map of the tube sends the
fundamental class of `X × X` to `±[X]`, which gives the evaluation on a slice
(`TauCeti.singularKronecker_tubeExtension_diagonal_slice`). For `c = [X]`, the class `c ⌢ α` is the
Poincaré dual of `α`, and `⟨α, b⟩` is an intersection number.

## Main results

* `TauCeti.singularCupPairing_singularCohomologyMap_tubeExtension`: the cup product of the extended
  class with a class pulled back along a retraction of the tube's core.
* `TauCeti.singularKronecker_tubeExtension_diagonal`: the evaluation of the diagonal class on
  `(c ⌢ α) × b`.
* `TauCeti.singularKronecker_tubeExtension_diagonal_slice`: the evaluation of a normalised diagonal
  class on a slice is `1`.
* `TauCeti.intersectionPairing_eq_singularKronecker_tubeExtension`: a normalised integral diagonal
  class computes the intersection pairing.
* `TauCeti.exists_evalFundamentalClass_tubeExtension_diagonal`: for an arbitrary Thom class, the
  intersection number `f_*[M] · g_*[N]` is an evaluation on the fundamental class of `M × N`, up to
  the sign of the evaluation on a slice.

## Implementation notes

The intersection pairing is stated for homology with chain coefficients `ℤ`, and evaluations on
fundamental classes for chain coefficients `ModuleCat.of ℤ (ULift ℤ)`. The two use different
(propositionally equal) `ℤ`-linear structures on the category of abelian groups, whence the
transport along `eqToHom` in `singularKronecker_tubeExtension_eqToHom_uliftInt`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11, Lemmas 11.8 and 11.9 and Theorem 11.10 (the diagonal cohomology class).
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11 and §12.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Module MonoidalCategory Set Topology

universe w

namespace TauCeti

/-! ### Coefficients in a commutative ring -/

section CommRing

variable {K : Type w} [CommRing K] {X : Type w} [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {δ : C(X, X × X)} {Φ : C(TotalSpace F E, X × X)} (hΦ : IsOpenEmbedding Φ)
  (hΦδ : ∀ b, Φ (zeroSection F E b) = δ b) (hδ : IsClosed (range δ)) {n : ℕ}
  (u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n)

/-- **The extended class against a class pulled back along a retraction.** Let `Φ` be a tube around
`δ : X → X × X`, let `r : X × X → X` satisfy `r ∘ δ = id`, and let `u` be a class of the Thom pair
of degree `n`, with extension `D` to `X × X`. Then `⟨r^*α ⌣ D, z⟩ = (-1)ᵖⁿ ⟨α, i^! z⟩` for
`α ∈ Hᵖ(X)`, where `i^!` is the shriek map of the tube. -/
theorem singularCupPairing_singularCohomologyMap_tubeExtension {p m : ℕ} (h : n + p = m)
    (h' : p + n = m) {r : C(X × X, X)} (hr : r.comp δ = ContinuousMap.id X)
    (α : (TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) p)
    (z : ((singularHomologyFunctor (ModuleCat.{w} K) m).obj (𝟙_ (ModuleCat.{w} K))).obj
      (TopCat.of (X × X))) :
    (TopCat.of (X × X)).singularCupPairing K h' z
        (TopCat.singularCohomologyMap (TopCat.ofHom r) p α)
        (tubeExtension (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) F E hΦ hΦδ hδ n u) =
      (-1) ^ (p * n) * ((TopCat.of X).singularKronecker K p α).hom
        (tubeShriek F E (𝟙_ (ModuleCat.{w} K)) hΦ hΦδ hδ n p m h u z) := by
  have hα : TopCat.singularCohomologyMap (TopCat.ofHom δ) p
      (TopCat.singularCohomologyMap (TopCat.ofHom r) p α) = α :=
    TopCat.singularCohomologyMap_singularCohomologyMap_apply_of_comp_eq_id
      (by rw [← TopCat.ofHom_comp, hr]; rfl) α
  have h1 := ConcreteCategory.congr_hom (singularKronecker_singularCup_tubeExtension F E
    (𝟙_ (ModuleCat.{w} K)) hΦ hΦδ hδ h u (TopCat.singularCohomologyMap (TopCat.ofHom r) p α)) z
  rw [hα] at h1
  rw [TopCat.singularCupPairing_gradedComm _ K h h', TopCat.singularCupPairing_apply, mul_comm n p]
  exact congrArg (_ * ·) h1

/-- **The diagonal class on a cap product times a class.** Let `Φ` be a tube around the diagonal of
a path-connected space `X`, and `D` the extension to `X × X` of a class of degree `n` of the Thom
pair. Then `⟨D, (c ⌢ α) × b⟩ = (-1)ᵖⁿ ⟨α, b⟩ ⟨D, c × [x₀]⟩`, where `c × [x₀]` is the image of `c ∈
Hₙ(X)` under `x ↦ (x, x₀)`. -/
theorem singularKronecker_tubeExtension_diagonal [PathConnectedSpace X]
    (hδx : ∀ x, δ x = (x, x)) {p q : ℕ} (h : p + q = n) (h' : q + p = n)
    (α : (TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) p)
    (c : ((singularHomologyFunctor (ModuleCat.{w} K) n).obj (𝟙_ (ModuleCat.{w} K))).obj
      (TopCat.of X))
    (b : ((singularHomologyFunctor (ModuleCat.{w} K) p).obj (𝟙_ (ModuleCat.{w} K))).obj
      (TopCat.of X)) (x₀ : X) :
    ((TopCat.of (X × X)).singularKronecker K n
        (tubeExtension (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) F E hΦ hΦδ hδ n u)).hom
        (TopCat.singularHomologyCrossBilinear K (TopCat.of X) (TopCat.of X) q p n h'
          ((TopCat.of X).singularCapLinearMap K h c α) b) =
      (-1) ^ (p * n) * (((TopCat.of X).singularKronecker K p α).hom b *
        ((TopCat.of (X × X)).singularKronecker K n
          (tubeExtension (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) F E hΦ hΦδ hδ n u)).hom
          (ContinuousMap.singularHomologyMap K n ⟨fun x ↦ (x, x₀), by fun_prop⟩ c)) := by
  refine TopCat.singularKronecker_singularHomologyCrossBilinear_singularCapLinearMap h h' _ α
    (fun z ↦ ?_) c b x₀
  exact (singularCupPairing_singularCohomologyMap_tubeExtension hΦ hΦδ hδ u (add_comm n p) rfl
    (r := ContinuousMap.fst) (ContinuousMap.ext fun x ↦ congrArg Prod.fst (hδx x)) α z).trans
    (singularCupPairing_singularCohomologyMap_tubeExtension hΦ hΦδ hδ u (add_comm n p) rfl
      (r := ContinuousMap.snd) (ContinuousMap.ext fun x ↦ congrArg Prod.snd (hδx x)) α z).symm

/-- **The diagonal class on a slice.** Suppose that the shriek map of a tube around the diagonal
sends `c × c` to `c`, for a class `c ∈ Hₙ(X)` on which some cohomology class has the value `1`; for
instance `c` may be the fundamental class of a closed oriented manifold. Then the extended class has
the value `1` on the image of `c` under every slice `x ↦ (x, x₀)`. -/
theorem singularKronecker_tubeExtension_diagonal_slice [PathConnectedSpace X]
    (hδx : ∀ x, δ x = (x, x))
    (c : ((singularHomologyFunctor (ModuleCat.{w} K) n).obj (𝟙_ (ModuleCat.{w} K))).obj
      (TopCat.of X))
    (hc : ∃ α : (TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n,
      ((TopCat.of X).singularKronecker K n α).hom c = 1)
    (hsh : tubeShriek F E (𝟙_ (ModuleCat.{w} K)) hΦ hΦδ hδ n n (n + n) rfl u
      (TopCat.singularHomologyCrossBilinear K (TopCat.of X) (TopCat.of X) n n (n + n) rfl c c) = c)
    (x₀ : X) :
    ((TopCat.of (X × X)).singularKronecker K n
        (tubeExtension (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) F E hΦ hΦδ hδ n u)).hom
        (ContinuousMap.singularHomologyMap K n ⟨fun x ↦ (x, x₀), by fun_prop⟩ c) = 1 := by
  obtain ⟨α, hα⟩ := hc
  have h1 := singularKronecker_tubeExtension_diagonal hΦ hΦδ hδ u hδx (add_zero n) (zero_add n) α
    c c x₀
  have h2 := singularCupPairing_singularCohomologyMap_tubeExtension hΦ hΦδ hδ u rfl rfl
    (r := ContinuousMap.fst) (ContinuousMap.ext fun x ↦ congrArg Prod.fst (hδx x)) α
    (TopCat.singularHomologyCrossBilinear K (TopCat.of X) (TopCat.of X) n n (n + n) rfl c c)
  have h3 := TopCat.singularCupPairing_singularCohomologyMap_fst_singularHomologyCrossBilinear
    (add_zero n) (rfl : n + n = n + n) (zero_add n) rfl c c α
    (tubeExtension (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) F E hΦ hΦδ hδ n u)
  rw [hα, one_mul] at h1
  have h4 := h1.symm.trans (h3.symm.trans h2)
  have h5 := (((isUnit_one.neg.pow (n * n)).mul_right_inj).1 h4).trans
    ((congrArg _ hsh).trans hα)
  exact h5

/-- **The normalised diagonal class on a cap product times a class.** If the shriek map of a tube
around the diagonal sends `c × c` to `c`, and some cohomology class has the value `1` on `c`, then
`⟨D, (c ⌢ α) × b⟩ = (-1)ᵖⁿ ⟨α, b⟩`. -/
theorem singularKronecker_tubeExtension_diagonal_of_tubeShriek_eq [PathConnectedSpace X]
    (hδx : ∀ x, δ x = (x, x)) {p q : ℕ} (h : p + q = n) (h' : q + p = n)
    (α : (TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) p)
    (c : ((singularHomologyFunctor (ModuleCat.{w} K) n).obj (𝟙_ (ModuleCat.{w} K))).obj
      (TopCat.of X))
    (hc : ∃ α : (TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n,
      ((TopCat.of X).singularKronecker K n α).hom c = 1)
    (hsh : tubeShriek F E (𝟙_ (ModuleCat.{w} K)) hΦ hΦδ hδ n n (n + n) rfl u
      (TopCat.singularHomologyCrossBilinear K (TopCat.of X) (TopCat.of X) n n (n + n) rfl c c) = c)
    (b : ((singularHomologyFunctor (ModuleCat.{w} K) p).obj (𝟙_ (ModuleCat.{w} K))).obj
      (TopCat.of X)) :
    ((TopCat.of (X × X)).singularKronecker K n
        (tubeExtension (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) F E hΦ hΦδ hδ n u)).hom
        (TopCat.singularHomologyCrossBilinear K (TopCat.of X) (TopCat.of X) q p n h'
          ((TopCat.of X).singularCapLinearMap K h c α) b) =
      (-1) ^ (p * n) * ((TopCat.of X).singularKronecker K p α).hom b := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine (singularKronecker_tubeExtension_diagonal hΦ hΦδ hδ u hδx h h' α c b x₀).trans ?_
  rw [singularKronecker_tubeExtension_diagonal_slice hΦ hΦδ hδ u hδx c hc hsh x₀, mul_one]

end CommRing

/-! ### Integral coefficients and the intersection pairing -/

section Integral

attribute [local instance 1100] ModuleCat.instLinear

variable {X EX : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [ChartedSpace EX X]
  [ChartedSpace (EX × EX) (X × X)] {n : ℕ} (oX : HomologicalOrientation X EX n)
  (hn : finrank ℝ EX = n)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {δ : C(X, X × X)} {Φ : C(TotalSpace F E, X × X)} (hΦ : IsOpenEmbedding Φ)
  (hΦδ : ∀ b, Φ (zeroSection F E b) = δ b) (hδ : IsClosed (range δ))
  {u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n}

omit [ChartedSpace (EX × EX) (X × X)] in
/-- Some integral cohomology class has the value `1` on the fundamental class of a closed oriented
path-connected manifold: the Poincaré dual of the class of a point. -/
theorem exists_singularKronecker_intFundamentalClass_eq_one [PathConnectedSpace X] :
    ∃ α : (TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n,
      ((TopCat.of X).singularKronecker ℤ n α).hom (oX.intFundamentalClass hn) = 1 := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine ⟨(oX.poincareDualEquiv hn (add_zero n)).symm
    (singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := TopCat.of X) x₀ (1 : ℤ)), ?_⟩
  rw [← TopCat.singularHomology₀ε_singularCapLinearMap, ← oX.poincareDualEquiv_apply,
    LinearEquiv.apply_symm_apply]
  exact singularHomology₀Section_singularHomology₀ε_apply ℤ (TopCat.of X) (ModuleCat.of ℤ ℤ) x₀ 1

/-- **The normalised diagonal class computes intersection numbers.** Let `X` be a closed
path-connected oriented manifold of dimension `n = 2p`, with a tube around its diagonal whose shriek
map sends `[X × X]_ℤ` to `[X]_ℤ`. Then `a · b = (-1)ᵖᵖ ⟨D, a × b⟩` for `a, b ∈ Hₚ(X; ℤ)`, where `D`
is the extended class. -/
theorem intersectionPairing_eq_singularKronecker_tubeExtension [PathConnectedSpace X]
    (hδx : ∀ x, δ x = (x, x)) {p : ℕ} (h : p + p = n)
    (hsh : tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦδ hδ n n (n + n) rfl u
      ((HomologicalOrientation.prod hn oX oX).intFundamentalClass
        (by rw [finrank_prod, hn])) = oX.intFundamentalClass hn)
    (a b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) :
    oX.intersectionPairing hn h a b =
      (-1) ^ (p * p) * ((TopCat.of (X × X)).singularKronecker ℤ n
        (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦδ hδ n u)).hom
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of X) (TopCat.of X) p p n h a b) := by
  obtain ⟨α, rfl⟩ := (oX.poincareDualEquiv hn h).surjective a
  rw [HomologicalOrientation.intFundamentalClass_prod hn hn] at hsh
  rw [oX.intersectionPairing_poincareDualEquiv_left, oX.poincareDualEquiv_apply]
  refine congrArg (_ * ·) ?_
  refine Eq.trans ?_ (singularKronecker_tubeExtension_diagonal_of_tubeShriek_eq hΦ hΦδ hδ u hδx h h
    α _ (exists_singularKronecker_intFundamentalClass_eq_one oX hn) hsh b).symm
  rw [← h, mul_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

end Integral

/-! ### Evaluations on fundamental classes -/

section ULift

variable {B Y G : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B] [TopologicalSpace Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G B]
  {C : Type} [TopologicalSpace C]
  {F : Type*} {E : C → Type} [∀ b, Zero (E b)] [TopologicalSpace (TotalSpace F E)] {δ : C(C, Y)}
  {Φ : C(TotalSpace F E, Y)} (hΦ : IsOpenEmbedding Φ)
  (hΦδ : ∀ b, Φ (zeroSection F E b) = δ b) (hδ : IsClosed (range δ)) {n : ℕ}

/-- The evaluation on `g_*[B]` of the extension of a class with coefficients `ULift ℤ`, computed
with coefficients `ℤ`. The hypothesis `hL` compares the two `ℤ`-linear structures in use. -/
private theorem singularKronecker_tubeExtension_eqToHom_uliftInt
    (o : HomologicalOrientation B G n) (hn : finrank ℝ G = n)
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) (g : C(B, Y))
    (hL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear) :
    (letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear;
      ((TopCat.of Y).singularKronecker ℤ n
        (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦδ hδ n
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦ letI := L
            (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n)
              hL) ((thomPair F E).uliftIntCoeffMap n u)))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom g)).hom (o.intFundamentalClass hn))) =
      (o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ)) g
        (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦδ
          hδ n u)).down := by
  refine (singularKronecker_tubeExtension_eqToHom hΦ hΦδ hδ _ _ hL _ _).trans ?_
  refine Eq.trans ?_ (singularKronecker_tubeExtension_uliftIntCoeffMap hΦ hΦδ hδ o hn g u)
  refine congrArg _ ?_
  rw [uliftIntHomologyIso_hom]
  exact (o.map_uliftIntIso_mapFundamentalClass hn g).symm

end ULift

section Manifold

variable {X EX : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [ChartedSpace EX X]
  {p : ℕ} (oX : HomologicalOrientation X EX (p + p))
  (hn : finrank ℝ EX = p + p)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (hF : finrank ℝ F = p + p)
  {E : X → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {δ : C(X, X × X)} {Φ : C(TotalSpace F E, X × X)} (hΦ : IsOpenEmbedding Φ)
  (hΦδ : ∀ b, Φ (zeroSection F E b) = δ b) (hδ : IsClosed (range δ))

/-- The case of a class whose shriek map sends `[X × X]_ℤ` to `[X]_ℤ`. -/
private theorem evalFundamentalClass_tubeExtension_diagonal_of_tubeShriek_eq
    [ChartedSpace (EX × EX) (X × X)]
    (hδx : ∀ x, δ x = (x, x))
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + p)}
    (hL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear)
    (hsh : letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear;
      tubeShriek F E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦδ hδ (p + p) (p + p) (p + p + (p + p)) rfl
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦ letI := L
          (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ))
            (p + p)) hL) ((thomPair F E).uliftIntCoeffMap (p + p) u))
        ((oX.prod hn oX).intFundamentalClass (by rw [finrank_prod, hn])) =
          oX.intFundamentalClass hn) :
    (∀ x₀ : X, (oX.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ))
        ⟨fun x ↦ (x, x₀), by fun_prop⟩ (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦδ hδ (p + p) u)).down = 1) ∧
      ∀ {M N EM EN : Type} [TopologicalSpace M] [T2Space M]
        [CompactSpace M] [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
        [ChartedSpace EM M] [TopologicalSpace N] [T2Space N] [CompactSpace N]
        [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [ChartedSpace EN N]
        [ChartedSpace (EM × EN) (M × N)] (oM : HomologicalOrientation M EM p)
        (oN : HomologicalOrientation N EN p) (hM : finrank ℝ EM = p) (hN : finrank ℝ EN = p)
        (f : C(M, X)) (g : C(N, X)),
        oX.intersectionPairing hn rfl
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
              (TopCat.ofHom f)).hom (oM.intFundamentalClass hM))
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
              (TopCat.ofHom g)).hom (oN.intFundamentalClass hN)) =
          (-1) ^ (p * p) * ((oM.prod hM oN).evalFundamentalClass
              (by rw [finrank_prod, hM, hN]) (ModuleCat.of ℤ (ULift.{0} ℤ)) (f.prodMap g)
              (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
                hΦδ hδ (p + p) u)).down := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace EX X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine ⟨fun x₀ ↦ ?_, fun oM oN hM hN f g ↦ ?_⟩
  · refine (singularKronecker_tubeExtension_eqToHom_uliftInt hΦ hΦδ hδ oX hn u _ hL).symm.trans ?_
    rw [HomologicalOrientation.intFundamentalClass_prod hn hn] at hsh
    let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
    exact singularKronecker_tubeExtension_diagonal_slice hΦ hΦδ hδ _ hδx _
      (exists_singularKronecker_intFundamentalClass_eq_one oX hn) hsh x₀
  · refine (intersectionPairing_eq_singularKronecker_tubeExtension oX hn hΦ hΦδ hδ hδx rfl hsh
      _ _).trans (congrArg _ ?_)
    refine Eq.trans ?_
      (singularKronecker_tubeExtension_eqToHom_uliftInt hΦ hΦδ hδ (oM.prod hM oN) _ u _ hL)
    refine congrArg _ ?_
    exact (HomologicalOrientation.map_prodMap_intFundamentalClass_prod hM hN oM oN
      (X := TopCat.of X) (Y := TopCat.of X) f g).symm

include hn hF in
/-- **A diagonal class computes intersection numbers.** Let `X` be a closed connected oriented
manifold of dimension `2p`, with a tube around its diagonal. The extension `D` to `X × X` of a Thom
class has the same value `ε = ±1` on all slices `X × {x₀}`, and for all maps `f : M → X` and
`g : N → X` from closed oriented `p`-manifolds,

`f_*[M] · g_*[N] = ε (-1)ᵖᵖ ⟨D, (f × g)_*[M × N]⟩`. -/
theorem exists_evalFundamentalClass_tubeExtension_diagonal (hδx : ∀ x, δ x = (x, x))
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + p)} (hu : IsThomClass F E (hF ▸ u)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∀ x₀ : X, (oX.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ))
        ⟨fun x ↦ (x, x₀), by fun_prop⟩ (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦδ hδ (p + p) u)).down = ε) ∧
      ∀ {M N EM EN : Type} [TopologicalSpace M] [T2Space M]
        [CompactSpace M] [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
        [ChartedSpace EM M] [TopologicalSpace N] [T2Space N] [CompactSpace N]
        [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [ChartedSpace EN N]
        [ChartedSpace (EM × EN) (M × N)] (oM : HomologicalOrientation M EM p)
        (oN : HomologicalOrientation N EN p) (hM : finrank ℝ EM = p) (hN : finrank ℝ EN = p)
        (f : C(M, X)) (g : C(N, X)),
        oX.intersectionPairing hn rfl
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
              (TopCat.ofHom f)).hom (oM.intFundamentalClass hM))
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
              (TopCat.ofHom g)).hom (oN.intFundamentalClass hN)) =
          ε * ((-1) ^ (p * p) * ((oM.prod hM oN).evalFundamentalClass
              (by rw [finrank_prod, hM, hN]) (ModuleCat.of ℤ (ULift.{0} ℤ)) (f.prodMap g)
              (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
                hΦδ hδ (p + p) u)).down) := by
  have hL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear :=
    Subsingleton.elim _ _
  have ht := isThomClass_eqToHom _ _ hL hF _
    (IsThomClass.uliftIntCoeffMap (B := X) (F := F) (E := E) hF hu)
  let : ChartedSpace (EX × EX) (X × X) := prodChartedSpace EX X EX X
  rcases tubeShriek_intFundamentalClass_eq_or_eq_neg (oX.prod hn oX) (by rw [finrank_prod, hn])
    hΦ hΦδ hδ hF oX hn rfl ht with hsh | hsh
  · obtain ⟨h₁, h₂⟩ := evalFundamentalClass_tubeExtension_diagonal_of_tubeShriek_eq oX hn hΦ hΦδ hδ
      hδx hL hsh
    exact ⟨1, Or.inl rfl, h₁, fun oM oN hM hN f g ↦ (h₂ oM oN hM hN f g).trans (one_mul _).symm⟩
  · obtain ⟨h₁, h₂⟩ := evalFundamentalClass_tubeExtension_diagonal_of_tubeShriek_eq (u := -u) oX hn
      hΦ hΦδ hδ hδx hL (by
        simp only [map_neg]
        exact (congrArg Neg.neg hsh).trans (neg_neg _))
    refine ⟨-1, Or.inr rfl, fun x₀ ↦ ?_, fun oM oN hM hN f g ↦ (h₂ oM oN hM hN f g).trans ?_⟩
    · have := h₁ x₀
      simp only [map_neg, ULift.neg_down] at this
      omega
    · simp only [map_neg, ULift.neg_down]
      ring

end Manifold

end TauCeti
