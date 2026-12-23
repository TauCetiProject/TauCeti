/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Coresolution
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Delta
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Unit
public import TauCeti.RepresentationTheory.LinearCharacter.Tensor
import Mathlib.RingTheory.Ideal.Int
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Associativity
import TauCeti.RepresentationTheory.Homological.TateCohomology.NakayamaRim
import TauCeti.RepresentationTheory.Rep.Coresolution

/-!
# Periodicity from cohomologically trivial resolutions

Let `G` be a finite group and let

`0 → L → Cₙ → ⋯ → C₀ → ℤ → 0`

be an exact sequence of representations of `G`, where each `Cᵢ` is free as an abelian group and
cohomologically trivial. Let `e ∈ Ĥⁿ⁺¹(G, L)` be the image of `1 ∈ Ĥ⁰(G, ℤ)` under the `n + 1`
connecting maps of the sequence. Then cup product with `e` is a bijection
`Ĥᵖ(G, M) → Ĥᵖ⁺ⁿ⁺¹(G, M ⊗ L)` for every `p ∈ ℤ` and every representation `M`
(`TauCeti.TateCohomology.cup_coresolutionClass_bijective_int`).

If `L = ℤ_χ` is `ℤ` with the action through a character `χ : G → {±1}`, then `ℤ_χ ⊗ ℤ_χ ≅ ℤ`, and
cup product with the class of `e ∪ e` in `Ĥ²⁽ⁿ⁺¹⁾(G, ℤ)` is a bijection
`Ĥᵖ(G, M) → Ĥᵖ⁺²⁽ⁿ⁺¹⁾(G, M)`. So the Tate cohomology of `G` is periodic, and its period divides
`2(n + 1)`. If `χ` is trivial, cup product with `e` itself shows that the period divides `n + 1`.
For example, the sequence `0 → ℤ → ℤ[G] → ℤ[G] → ℤ → 0` of a finite cyclic group gives a class in
`Ĥ²(G, ℤ)`.

The exact sequence is a coresolution of `L` with the `n + 1` terms `Cₙ, …, C₀`
(`CategoryTheory.ComposableArrows.IsCoresolution`), together with an isomorphism from its last
cosyzygy, the cokernel of `C₁ → C₀`, to the trivial representation. It is cut into the short exact
sequences `0 → Zᵢ → Iⁱ → Zᵢ₊₁ → 0` of its terms `Iⁱ = Cₙ₋ᵢ` and cosyzygies `Zᵢ`, with `Z₀ = L`.
These sequences split over the base ring. So they stay exact after tensoring with `M`, their
connecting maps are bijective because `M ⊗ Iⁱ` has no Tate cohomology, and cup products commute
with connecting maps up to sign.

## Main definitions

* `TauCeti.TateCohomology.cosyzygyδ`: the composite of the first `i + 1` connecting maps, from the
  Tate cohomology of the `(i + 1)`-st cosyzygy to that of the resolved representation.
* `TauCeti.TateCohomology.coresolutionClass`: the class `e`.

## Main results

* `TauCeti.TateCohomology.cup_cosyzygyδ_bijective_iff`: cup product with the image of `y` under
  `cosyzygyδ` is bijective exactly when cup product with `y` is.
* `TauCeti.TateCohomology.cup_coresolutionClass_bijective`: over any commutative ring, cup product
  with `e` is bijective on `Ĥᵖ(G, M)` if each `M ⊗ Cᵢ` has no Tate cohomology and each `Cᵢ` is
  projective over `k`.
* `TauCeti.TateCohomology.cup_coresolutionClass_bijective_of_isPrincipalIdealRing`: cup product with
  `e` is bijective for every `M` if the `Cᵢ` are cohomologically trivial and each `Cᵢ` is
  projective over `k`, over a principal ideal domain as in the theorem of Nakayama and Rim.
* `TauCeti.TateCohomology.cup_coresolutionClass_bijective_int`: the same over `ℤ`.
* `TauCeti.TateCohomology.rightUnitor_cup_coresolutionClass_sq_bijective_int`: the period
  `2(n + 1)` for `L = ℤ_χ`.
* `TauCeti.TateCohomology.rightUnitor_cup_coresolutionClass_bijective_int`: the period `n + 1` for
  `L = ℤ` with the trivial action.

## References

* C. Löh, *Group Cohomology*, lecture notes (2019), Theorem 4.3.7.
* K. S. Brown, *Cohomology of Groups*, Chapter VI, §9.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory

namespace TauCeti.TateCohomology

section Connecting

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] {n : ℕ}

/-- **The iterated connecting map of a coresolution.** For a coresolution `S` of `X = S.obj' 1`, the
composite `Ĥ^q(G, Zᵢ₊₁) ⟶ Ĥ^(q+1)(G, Zᵢ) ⟶ ⋯ ⟶ Ĥ^(q+i+1)(G, X)` of the connecting maps of the
short exact sequences `0 → Zⱼ → Iʲ → Zⱼ₊₁ → 0` for `j = i, …, 0`, where `Zⱼ` is the `j`-th cosyzygy
and `Z₀ ≅ X`. -/
def cosyzygyδ {S : ComposableArrows (Rep k G) (n + 1)} (hS : S.IsCoresolution) :
    ∀ (i : ℕ) (hi : i < n) (q r : ℤ) (_ : q + ((i : ℤ) + 1) = r),
      tateCohomology (S.cosyzygy (i + 1)) q ⟶ tateCohomology (S.obj' 1) r
  | 0, hi, q, r, h =>
    (_root_.TateCohomology.map_tateComplexFunctor_shortExact
      (hS.shortExact_cosyzygy 0 hi)).δ q r (by simpa using h : q + 1 = r) ≫
        (tateCohomologyFunctor r).map hS.cosyzygyZeroIso.hom
  | i + 1, hi, q, r, h =>
    _root_.TateCohomology.δ (hS.shortExact_cosyzygy (i + 1) hi) q ≫
      cosyzygyδ hS i (by omega) (q + 1) r (by omega)

variable {S : ComposableArrows (Rep k G) (n + 1)} (hS : S.IsCoresolution)

/-- The iterated connecting map from the first cosyzygy is the connecting map of
`0 → Z₀ → I⁰ → Z₁ → 0`, followed by the identification of `Z₀` with the resolved representation. -/
theorem cosyzygyδ_zero (hi : 0 < n) (q : ℤ) (h : q + (((0 : ℕ) : ℤ) + 1) = q + 1) :
    cosyzygyδ hS 0 hi q (q + 1) h =
      _root_.TateCohomology.δ (hS.shortExact_cosyzygy 0 hi) q ≫
        (tateCohomologyFunctor (q + 1)).map hS.cosyzygyZeroIso.hom :=
  -- `TateCohomology.δ hS n` is by definition the connecting map
  -- `(map_tateComplexFunctor_shortExact hS).δ n (n + 1) rfl` used in the zero case of `cosyzygyδ`.
  (rfl)

/-- The iterated connecting map from the `(i + 2)`-nd cosyzygy is the connecting map to the
`(i + 1)`-st one, followed by the iterated connecting map from there. -/
theorem cosyzygyδ_succ (i : ℕ) (hi : i + 1 < n) (q r : ℤ) (h : q + (((i + 1 : ℕ) : ℤ) + 1) = r) :
    cosyzygyδ hS (i + 1) hi q r h =
      _root_.TateCohomology.δ (hS.shortExact_cosyzygy (i + 1) hi) q ≫
        cosyzygyδ hS i (by omega) (q + 1) r (by omega) :=
  (rfl)

/-- **Cup product with an iterated connecting class.** Let `S` be a coresolution whose terms and
last cosyzygy are projective over `k`, and `M` a representation such that `M ⊗ I` has no Tate
cohomology for each term `I` of `S`. Then, for a class `y` of a cosyzygy, cup product with the image
of `y` under the iterated connecting map is bijective on `Ĥᵖ(G, M)` if and only if cup product with
`y` is. -/
theorem cup_cosyzygyδ_bijective_iff (M : Rep k G)
    (hlast : Module.Projective k (S.cosyzygy n).V)
    (hP : ∀ (i : ℕ) (hi : i < n), Module.Projective k (S.obj' (i + 2)).V)
    (hM : ∀ (i : ℕ) (hi : i < n) (j : ℤ), IsZero (tateCohomology (M ⊗ S.obj' (i + 2)) j))
    (i : ℕ) (hi : i < n) {p q r a b : ℤ} (h : q + ((i : ℤ) + 1) = r) (ha : p + q = a)
    (hb : p + r = b) (y : tateCohomology (S.cosyzygy (i + 1)) q) :
    (Function.Bijective fun x : tateCohomology M p ↦
        cup M (S.obj' 1) p r b hb x (cosyzygyδ hS i hi q r h y)) ↔
      Function.Bijective fun x : tateCohomology M p ↦
        cup M (S.cosyzygy (i + 1)) p q a ha x y := by
  induction i generalizing q a with
  | zero =>
    obtain rfl : r = q + 1 := by omega
    obtain rfl : b = a + 1 := by omega
    have := Rep.projective_cosyzygy hS hlast hP 1 (by omega)
    obtain ⟨s, hs⟩ := Rep.exists_leftInverse_of_projective (hS.shortExact_cosyzygy 0 hi)
    simp only [cosyzygyδ_zero, ModuleCat.comp_apply]
    exact (cup_map_right_bijective_iff M hS.cosyzygyZeroIso hb _).trans
      (cup_δ_bijective_iff_of_leftInverse M (hS.shortExact_cosyzygy 0 hi) hs ha
        (hM 0 hi _) (hM 0 hi _) y)
  | succ i ih =>
    have := Rep.projective_cosyzygy hS hlast hP (i + 2) hi
    obtain ⟨s, hs⟩ := Rep.exists_leftInverse_of_projective (hS.shortExact_cosyzygy (i + 1) hi)
    simp only [cosyzygyδ_succ, ModuleCat.comp_apply]
    exact (ih (q := q + 1) (a := a + 1) (by omega) (by omega) (by omega) _).trans
      (cup_δ_bijective_iff_of_leftInverse M (hS.shortExact_cosyzygy (i + 1) hi) hs ha
        (hM (i + 1) hi _) (hM (i + 1) hi _) y)

end Connecting

section CoresolutionClass

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] {n : ℕ}
  {S : ComposableArrows (Rep k G) (n + 2)} (hS : S.IsCoresolution)
  (e : S.cosyzygy (n + 1) ≅ 𝟙_ (Rep k G))

/-- **The class of an exact sequence** `0 → L → Cₙ → ⋯ → C₀ → k → 0` of representations, given as a
coresolution `S` of `L = S.obj' 1` with `n + 1` terms and an isomorphism `e` from its last cosyzygy
to the trivial representation: the image in `Ĥⁿ⁺¹(G, L)` of the class of `1` in `Ĥ⁰(G, k)` under
the `n + 1` connecting maps. -/
def coresolutionClass : tateCohomology (S.obj' 1) ((n : ℤ) + 1) :=
  cosyzygyδ hS n (Nat.lt_succ_self n) 0 ((n : ℤ) + 1) (zero_add _)
    ((tateCohomologyFunctor 0).map e.inv cupUnit)

/-- The class of an exact sequence is the image of the class of `1` under the iterated connecting
map. -/
theorem coresolutionClass_def :
    coresolutionClass hS e = cosyzygyδ hS n (Nat.lt_succ_self n) 0 ((n : ℤ) + 1) (zero_add _)
      ((tateCohomologyFunctor 0).map e.inv cupUnit) :=
  (rfl)

/-- **Periodicity from a resolution without Tate cohomology.** Let
`0 → L → Cₙ → ⋯ → C₀ → k → 0` be an exact sequence of representations of a finite group `G` over a
commutative ring `k`, where each `Cᵢ` is projective over `k`. Let `M` be a representation such that
`M ⊗ Cᵢ` has no Tate cohomology for every `i`. Then cup product with the class of the sequence is a
bijection `Ĥᵖ(G, M) → Ĥᵖ⁺ⁿ⁺¹(G, M ⊗ L)` for every `p`. -/
theorem cup_coresolutionClass_bijective
    (hP : ∀ (i : ℕ) (hi : i < n + 1), Module.Projective k (S.obj' (i + 2)).V) (M : Rep k G)
    (hM : ∀ (i : ℕ) (hi : i < n + 1) (j : ℤ), IsZero (tateCohomology (M ⊗ S.obj' (i + 2)) j))
    {p r : ℤ} (h : p + ((n : ℤ) + 1) = r) :
    Function.Bijective fun x : tateCohomology M p ↦
      cup M (S.obj' 1) p ((n : ℤ) + 1) r h x (coresolutionClass hS e) := by
  have hunit : Module.Projective k (𝟙_ (Rep k G)).V := inferInstanceAs (Module.Projective k k)
  have hlast : Module.Projective k (S.cosyzygy (n + 1)).V :=
    .of_split e.hom.hom.toLinearMap e.inv.hom.toLinearMap (LinearMap.ext (Rep.inv_hom_apply _ _ e))
  rw [coresolutionClass_def]
  refine (cup_cosyzygyδ_bijective_iff hS M hlast hP hM n (Nat.lt_succ_self n) (zero_add _)
    (add_zero p) h _).2 ((cup_map_right_bijective_iff M e.symm (add_zero p) cupUnit).2 ?_)
  simp only [cup_zero_right]
  exact cupH0_cupUnit_bijective M p

/-- **Periodicity from a cohomologically trivial resolution.** Let `k` be a principal ideal domain
of characteristic zero in which every prime number is a unit or generates a maximal ideal. Let
`0 → L → Cₙ → ⋯ → C₀ → k → 0` be an exact sequence of representations of a finite group `G`, where
each `Cᵢ` is projective over `k` and cohomologically trivial. Then cup product with the class of the
sequence is a bijection `Ĥᵖ(G, M) → Ĥᵖ⁺ⁿ⁺¹(G, M ⊗ L)` for every `p` and every `M`. -/
theorem cup_coresolutionClass_bijective_of_isPrincipalIdealRing [IsDomain k]
    [IsPrincipalIdealRing k] [CharZero k]
    (hk : ∀ p : ℕ, p.Prime → IsUnit (p : k) ∨ (Ideal.span {(p : k)}).IsMaximal)
    (hP : ∀ (i : ℕ) (hi : i < n + 1), Module.Projective k (S.obj' (i + 2)).V)
    (hC : ∀ (i : ℕ) (hi : i < n + 1) (H : Subgroup G) [Fintype H] (j : ℤ),
      IsZero (tateCohomology (Rep.res H.subtype (S.obj' (i + 2))) j))
    (M : Rep k G) {p r : ℤ} (h : p + ((n : ℤ) + 1) = r) :
    Function.Bijective fun x : tateCohomology M p ↦
      cup M (S.obj' 1) p ((n : ℤ) + 1) r h x (coresolutionClass hS e) := by
  refine cup_coresolutionClass_bijective hS e hP M (fun i hi j ↦ ?_) h
  have := hP i hi
  exact isZero_of_forall_isZero_res (M ⊗ S.obj' (i + 2)) (fun H _ m ↦
    Rep.isZero_res_tensor_of_isZero_res_of_flat_right hk (S.obj' (i + 2)) (hC i hi) M H m) j

end CoresolutionClass

/-- **Periodicity from a cohomologically trivial resolution, over `ℤ`.** Let
`0 → L → Cₙ → ⋯ → C₀ → ℤ → 0` be an exact sequence of representations of a finite group `G`, where
each `Cᵢ` is free as an abelian group and cohomologically trivial. Then cup product with the class
`e ∈ Ĥⁿ⁺¹(G, L)` of the sequence is a bijection `Ĥᵖ(G, M) → Ĥᵖ⁺ⁿ⁺¹(G, M ⊗ L)` for every `p` and
every `M`. -/
theorem cup_coresolutionClass_bijective_int {G : Type} [Group G] [Fintype G] {n : ℕ}
    {S : ComposableArrows (Rep ℤ G) (n + 2)} (hS : S.IsCoresolution)
    (e : S.cosyzygy (n + 1) ≅ 𝟙_ (Rep ℤ G))
    (hfree : ∀ (i : ℕ) (hi : i < n + 1), Module.Free ℤ (S.obj' (i + 2)).V)
    (hC : ∀ (i : ℕ) (hi : i < n + 1) (H : Subgroup G) [Fintype H] (j : ℤ),
      IsZero (tateCohomology (Rep.res H.subtype (S.obj' (i + 2))) j))
    (M : Rep ℤ G) {p r : ℤ} (h : p + ((n : ℤ) + 1) = r) :
    Function.Bijective fun x : tateCohomology M p ↦
      cup M (S.obj' 1) p ((n : ℤ) + 1) r h x (coresolutionClass hS e) :=
  cup_coresolutionClass_bijective_of_isPrincipalIdealRing hS e
    (fun p hp ↦ .inr (@Int.ideal_span_isMaximal_of_prime p ⟨hp⟩))
    (fun i hi ↦ have := hfree i hi; inferInstance) hC M h

section Period

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {S : ComposableArrows (Rep ℤ G) (n + 2)}
  (hS : S.IsCoresolution) (e : S.cosyzygy (n + 1) ≅ 𝟙_ (Rep ℤ G))
  (hfree : ∀ (i : ℕ) (hi : i < n + 1), Module.Free ℤ (S.obj' (i + 2)).V)
  (hC : ∀ (i : ℕ) (hi : i < n + 1) (H : Subgroup G) [Fintype H] (j : ℤ),
    IsZero (tateCohomology (Rep.res H.subtype (S.obj' (i + 2))) j))

include hfree hC

/-- **The period `2(n + 1)`.** Let `0 → ℤ_χ → Cₙ → ⋯ → C₀ → ℤ → 0` be an exact sequence of
representations of a finite group `G`, where `χ : G → {±1}` is a character and each `Cᵢ` is free as
an abelian group and cohomologically trivial. Let `e ∈ Ĥⁿ⁺¹(G, ℤ_χ)` be its class. Then cup product
with the image of `e ∪ e` in `Ĥ²⁽ⁿ⁺¹⁾(G, ℤ)` under `ℤ_χ ⊗ ℤ_χ ≅ ℤ` is a bijection
`Ĥᵖ(G, M) → Ĥᵖ⁺²⁽ⁿ⁺¹⁾(G, M)` for every `p` and every `M`. The isomorphism `i` identifies the left
end of the sequence with `ℤ_χ`. -/
theorem rightUnitor_cup_coresolutionClass_sq_bijective_int (χ : G →* ℤˣ)
    (i : S.obj' 1 ≅ Rep.of (Representation.ofLinearCharacter χ)) (M : Rep ℤ G) {p r : ℤ}
    (h : p + 2 * ((n : ℤ) + 1) = r) :
    Function.Bijective fun x : tateCohomology M p ↦
      (tateCohomologyFunctor r).map (ρ_ M).hom
        (cup M (𝟙_ (Rep ℤ G)) p (2 * ((n : ℤ) + 1)) r h x
          ((tateCohomologyFunctor (2 * ((n : ℤ) + 1))).map
            ((i ⊗ᵢ i) ≪≫ Rep.ofLinearCharacterTensorIsoOfMulEqOne
              (MonoidHom.ext fun g ↦ Int.units_mul_self (χ g) : χ * χ = 1)).hom
            (cup (S.obj' 1) (S.obj' 1) ((n : ℤ) + 1) ((n : ℤ) + 1) (2 * ((n : ℤ) + 1))
              (two_mul _).symm (coresolutionClass hS e) (coresolutionClass hS e)))) :=
  rightUnitor_cup_cup_self_bijective (coresolutionClass hS e)
    (fun M _ _ h ↦ cup_coresolutionClass_bijective_int hS e hfree hC M h) _ M h

/-- **The period `n + 1` for the trivial character.** Let `0 → ℤ → Cₙ → ⋯ → C₀ → ℤ → 0` be an exact
sequence of representations of a finite group `G`, where `G` acts trivially on both copies of `ℤ`
and each `Cᵢ` is free as an abelian group and cohomologically trivial. Then cup product with its
class in `Ĥⁿ⁺¹(G, ℤ)` is a bijection `Ĥᵖ(G, M) → Ĥᵖ⁺ⁿ⁺¹(G, M)` for every `p` and every `M`. The
isomorphism `i` identifies the left end of the sequence with `ℤ`. -/
theorem rightUnitor_cup_coresolutionClass_bijective_int (i : S.obj' 1 ≅ 𝟙_ (Rep ℤ G))
    (M : Rep ℤ G) {p r : ℤ} (h : p + ((n : ℤ) + 1) = r) :
    Function.Bijective fun x : tateCohomology M p ↦
      (tateCohomologyFunctor r).map (ρ_ M).hom
        (cup M (𝟙_ (Rep ℤ G)) p ((n : ℤ) + 1) r h x
          ((tateCohomologyFunctor ((n : ℤ) + 1)).map i.hom (coresolutionClass hS e))) :=
  rightUnitor_cup_map_bijective (coresolutionClass hS e) i M h
    (cup_coresolutionClass_bijective_int hS e hfree hC M h)

end Period

end TauCeti.TateCohomology
