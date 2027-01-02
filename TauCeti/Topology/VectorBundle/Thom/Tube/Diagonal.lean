/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.DiagonalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological
public import TauCeti.Topology.VectorBundle.Thom.IntersectionPairing

/-!
# The Thom class of a tube around the diagonal

Let `X` be a closed connected topological manifold of dimension `n` with an orientation `oX`, and
let `Φ` be a tube around the diagonal `δ : X → X × X`: an open embedding of the total space of a
vector bundle over `X` restricting to `δ` on the zero section. A Thom class of the bundle extends by
zero to a class `D ∈ Hⁿ(X × X; ℤ)` (`TauCeti.tubeExtension`), the **diagonal class**. This file
proves that `D` computes intersection numbers up to sign: for `a, b ∈ Hₚ(X; ℤ)`, with `n = 2p`,

`a · b = ε (-1)ᵖᵖ ⟨D, a × b⟩`,

where the sign `ε = ±1` is the evaluation of `D` on any slice `X × {x₀}`
(`TauCeti.exists_evalFundamentalClass_tubeExtension_diagonal`). The sign compares the orientation of
the bundle with that of `X`. It is not determined here, because the applications multiply `D` by the
same sign twice. If the shriek map of the tube sends `[X × X]` to `[X]`, then
`a · b = (-1)ᵖᵖ ⟨D, a × b⟩` for all `a, b ∈ Hₚ(X; ℤ)`
(`TauCeti.intersectionPairing_eq_singularKronecker_tubeExtension`).

The proof uses two properties of `D`. A map `r : X × X → X` with `r ∘ δ = id`, such as either
projection, satisfies `⟨r^*α ⌣ D, z⟩ = ± ⟨α, i^! z⟩`, for the shriek map `i^!` of the tube
(`TauCeti.singularCupPairing_singularCohomologyMap_tubeExtension`). So `D` does not distinguish the
two projections, and `⟨D, (c ⌢ α) × b⟩ = (-1)ᵖⁿ ⟨α, b⟩ ⟨D, c × [x₀]⟩`
(`TauCeti.singularKronecker_tubeExtension_diagonal`). Second, the shriek map of the tube sends the
fundamental class of `X × X` to `±[X]`, which gives the evaluation on a slice
(`TauCeti.singularKronecker_tubeExtension_diagonal_slice`). For `c = [X]`, the class `c ⌢ α` is the
Poincaré dual of `α`, and `⟨α, b⟩` is an intersection number.

## Main results

* `TauCeti.singularKronecker_tubeExtension_diagonal`: the evaluation of the diagonal class on
  `(c ⌢ α) × b`.
* `TauCeti.singularKronecker_tubeExtension_diagonal_slice`: the evaluation of a normalised diagonal
  class on a slice is `1`.
* `TauCeti.intersectionPairing_eq_singularKronecker_tubeExtension`: a normalised integral diagonal
  class computes the intersection pairing.
* `TauCeti.exists_evalFundamentalClass_tubeExtension_diagonal`: for an arbitrary Thom class, the
  intersection pairing is `(-1)ᵖᵖ ⟨D, a × b⟩`, up to the sign `ε` of the evaluation on a slice.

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
  exact (singularCupPairing_singularCohomologyMap_tubeExtension hΦ hΦδ hδ (add_comm n p) rfl u
    (r := ContinuousMap.fst) (ContinuousMap.ext fun x ↦ congrArg Prod.fst (hδx x)) α z).trans
    (singularCupPairing_singularCohomologyMap_tubeExtension hΦ hΦδ hδ (add_comm n p) rfl u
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
  have h2 := singularCupPairing_singularCohomologyMap_tubeExtension hΦ hΦδ hδ rfl rfl u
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
    α _ (oX.exists_singularKronecker_intFundamentalClass_eq_one hn) hsh b).symm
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

/-- Reading an integral class with coefficients `ULift ℤ` and back is the identity. The class is
stated with the unit coefficients, which agree with `ℤ` only by unfolding. -/
private theorem uliftIntHomologyIso_inv_hom_apply_unit {Z : TopCat.{0}} {m : ℕ}
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (𝟙_ (ModuleCat.{0} ℤ))).obj Z) :
    (uliftIntHomologyIso Z m).hom.hom ((uliftIntHomologyIso Z m).inv.hom y) = y :=
  (uliftIntHomologyIso Z m).inv_hom_id_apply y

/-- The image of the integral fundamental class is the image of the fundamental class with
coefficients `ULift ℤ`, in the presentation with unit coefficients. -/
private theorem map_intFundamentalClass_eq_uliftIntHomologyIso_hom
    (o : HomologicalOrientation B G n) (hn : finrank ℝ G = n) (g : C(B, Y)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom g)).hom (o.intFundamentalClass hn) =
      (uliftIntHomologyIso (TopCat.of Y) n).hom.hom (o.mapFundamentalClass hn g) := by
  rw [uliftIntHomologyIso_hom]
  exact (o.map_uliftIntIso_mapFundamentalClass hn g).symm

/-- The Kronecker pairing of the extension of a class with coefficients `ULift ℤ` with an integral
class, computed with coefficients `ℤ`. The hypothesis `hL` compares the two `ℤ`-linear structures in
use. -/
private theorem singularKronecker_tubeExtension_eqToHom_uliftInt_apply
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (hL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of Y)) :
    (letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear;
      ((TopCat.of Y).singularKronecker ℤ n
        (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦδ hδ n
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦ letI := L
            (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n)
              hL) ((thomPair F E).uliftIntCoeffMap n u)))).hom y) =
      (((TopCat.of Y).singularKronecker ℤ n
        (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦδ
          hδ n u)).hom ((uliftIntHomologyIso (TopCat.of Y) n).inv.hom y)).down := by
  have h := TopCat.singularKronecker_uliftIntegralCohomologyEquiv (TopCat.of Y) n
    (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦδ
      hδ n u) ((uliftIntHomologyIso (TopCat.of Y) n).inv.hom y)
  rwa [uliftIntegralCohomologyEquiv_tubeExtension hΦ hΦδ hδ n u,
    uliftIntHomologyIso_inv_hom_apply_unit] at h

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
  refine (singularKronecker_tubeExtension_eqToHom_uliftInt_apply hΦ hΦδ hδ u hL _).trans ?_
  rw [map_intFundamentalClass_eq_uliftIntHomologyIso_hom, o.evalFundamentalClass_apply]
  exact congrArg (ULift.down ∘ ((TopCat.of Y).singularKronecker ℤ n
    (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦδ hδ
      n u)).hom) ((uliftIntHomologyIso (TopCat.of Y) n).hom_inv_id_apply _)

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
      (∀ a b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
          (TopCat.of X),
        oX.intersectionPairing hn rfl a b =
          ((-1) ^ (p * p) * (((TopCat.of (X × X)).singularKronecker ℤ (p + p)
              (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
                hΦδ hδ (p + p) u)).hom ((uliftIntHomologyIso (TopCat.of (X × X)) (p + p)).inv.hom
              (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of X) (TopCat.of X) p p (p + p) rfl
                a b))).down)) := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace EX X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine ⟨fun x₀ ↦ ?_, fun a b ↦ ?_⟩
  · refine (singularKronecker_tubeExtension_eqToHom_uliftInt hΦ hΦδ hδ oX hn u _ hL).symm.trans ?_
    rw [HomologicalOrientation.intFundamentalClass_prod hn hn] at hsh
    let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
    -- The slice lemma is stated with `ContinuousMap.singularHomologyMap` and the goal with the map
    -- of `singularHomologyFunctor`; they agree by definition
    -- (`ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map`).
    exact singularKronecker_tubeExtension_diagonal_slice hΦ hΦδ hδ _ hδx _
      (oX.exists_singularKronecker_intFundamentalClass_eq_one hn) hsh x₀
  · exact (intersectionPairing_eq_singularKronecker_tubeExtension oX hn hΦ hΦδ hδ hδx rfl hsh
      a b).trans (congrArg _ (singularKronecker_tubeExtension_eqToHom_uliftInt_apply hΦ hΦδ hδ u
      hL _))

/-- The Kronecker evaluation of the negative of a class with coefficients `ULift ℤ`. -/
private theorem singularKronecker_neg_apply_down {Y : TopCat.{0}} {n : ℕ}
    (c : Y.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj Y) :
    ((Y.singularKronecker ℤ n (-c)).hom z).down = -((Y.singularKronecker ℤ n c).hom z).down := by
  rw [map_neg, ModuleCat.hom_neg, LinearMap.neg_apply, ULift.neg_down]

include hn hF in
/-- **A diagonal class computes intersection numbers.** Let `X` be a closed connected oriented
manifold of dimension `2p`, with a tube around its diagonal. The extension `D` to `X × X` of a Thom
class has the same value `ε = ±1` on all slices `X × {x₀}`, and the intersection pairing is
`a · b = ε (-1)ᵖᵖ ⟨D, a × b⟩`. -/
theorem exists_evalFundamentalClass_tubeExtension_diagonal (hδx : ∀ x, δ x = (x, x))
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + p)} (hu : IsThomClass F E (hF ▸ u)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∀ x₀ : X, (oX.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ))
        ⟨fun x ↦ (x, x₀), by fun_prop⟩ (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦδ hδ (p + p) u)).down = ε) ∧
      (∀ a b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
          (TopCat.of X),
        oX.intersectionPairing hn rfl a b =
          ε * (((-1) ^ (p * p) * (((TopCat.of (X × X)).singularKronecker ℤ (p + p)
              (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
                hΦδ hδ (p + p) u)).hom ((uliftIntHomologyIso (TopCat.of (X × X)) (p + p)).inv.hom
              (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of X) (TopCat.of X) p p (p + p) rfl
                a b))).down))) := by
  have hL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear :=
    Subsingleton.elim _ _
  have ht := isThomClass_eqToHom _ _ hL hF _
    (IsThomClass.uliftIntCoeffMap (B := X) (F := F) (E := E) hF hu)
  let : ChartedSpace (EX × EX) (X × X) := prodChartedSpace EX X EX X
  rcases tubeShriek_intFundamentalClass_eq_or_eq_neg (oX.prod hn oX) (by rw [finrank_prod, hn])
    hΦ hΦδ hδ hF oX hn rfl ht with hsh | hsh
  · obtain ⟨h₁, h₂⟩ := evalFundamentalClass_tubeExtension_diagonal_of_tubeShriek_eq oX hn hΦ
      hΦδ hδ hδx hL hsh
    exact ⟨1, Or.inl rfl, h₁, fun a b ↦ (h₂ a b).trans (one_mul _).symm⟩
  · obtain ⟨h₁, h₂⟩ := evalFundamentalClass_tubeExtension_diagonal_of_tubeShriek_eq (u := -u)
      oX hn hΦ hΦδ hδ hδx hL (by
        simp only [map_neg]
        exact (congrArg Neg.neg hsh).trans (neg_neg _))
    refine ⟨-1, Or.inr rfl, fun x₀ ↦ ?_, fun a b ↦ (h₂ a b).trans ?_⟩
    · have := h₁ x₀
      simp only [map_neg, ULift.neg_down] at this
      omega
    · rw [map_neg]
      refine (congrArg ((-1 : ℤ) ^ (p * p) * ·) (singularKronecker_neg_apply_down _ _)).trans ?_
      rw [mul_neg, neg_one_mul]

end Manifold

end TauCeti
