/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Product
public import TauCeti.RepresentationTheory.Rep.Ihom
import TauCeti.CategoryTheory.Monoidal.Closed.Unit
import TauCeti.RepresentationTheory.Homological.TateCohomology.Connecting.Evaluation
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Delta
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Functoriality

/-!
# The Tate cup product followed by evaluation

Let `G` be a finite group and let `M` and `N` be representations of `G` over `k`. The Tate cup
product followed by the evaluation `M ⊗ Homₖ(M, N) ⟶ N`, `m ⊗ f ↦ f m`, is a pairing

`Ĥᵖ(G, M) × Ĥ^q(G, Homₖ(M, N)) → Ĥ^r(G, N)` for `p + q = r`

(`TauCeti.TateCohomology.cupEv`). The class in degree zero of an equivariant map `φ : M ⟶ N` acts
by the map that `φ` induces on Tate cohomology (`TauCeti.TateCohomology.cupEv_zero_right`).

The main result is the rule for dimension shifting in `M`. A short exact sequence
`0 → M₁ → M₂ → M₃ → 0` split over `k` has a dual sequence
`0 → Homₖ(M₃, N) → Homₖ(M₂, N) → Homₖ(M₁, N) → 0`, and the connecting maps of the two sequences are
adjoint for the pairings up to sign: `⟨δ x, y⟩ = -(-1)ᵖ ⟨x, δ y⟩`
(`TauCeti.TateCohomology.cupEv_δ_left`). For `N = ℚ/ℤ` this rule carries Tate duality from one
degree to all degrees (Brown, Chapter VI, §7).

## Main definitions

* `TauCeti.TateCohomology.cupEv`: the cup product followed by evaluation.

## Main statements

* `TauCeti.TateCohomology.cupEv_zero_right`: the pairing with the degree-zero class of an
  equivariant map.
* `TauCeti.TateCohomology.cupEv_map_left`, `TauCeti.TateCohomology.cupEv_map_right`,
  `TauCeti.TateCohomology.cupEv_map_pre_comp_ihom_map`: naturality in `M`, in `N` and in both.
* `TauCeti.TateCohomology.cupEv_map_unitIsoSelf_inv`: for the trivial representation `M = k`, the
  pairing is the cup product.
* `TauCeti.TateCohomology.map_cupEv`: naturality along an isomorphism of groups.
* `TauCeti.TateCohomology.cupEv_δ_left`: the connecting maps of a `k`-split short exact sequence and
  of its dual are adjoint up to sign.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter VI, §7.
* H. Cartan and S. Eilenberg, *Homological Algebra*, Chapter XII.
-/

public noncomputable section

universe u

open CategoryTheory MonoidalCategory Rep

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- The evaluation, with source and target in the form in which the cup product produces them. -/
private abbrev evHom (M N : Rep k G) : M ⊗ (ihom M).obj N ⟶ N := (ihom.ev M).app N

variable [Fintype G]

/-- **The cup product followed by evaluation**, `Ĥᵖ(G, M) × Ĥ^q(G, Homₖ(M, N)) → Ĥ^r(G, N)` for
`p + q = r`: the Tate cup product with values in `Ĥ^r(G, M ⊗ Homₖ(M, N))`, followed by the map
induced by `m ⊗ f ↦ f m`. -/
def cupEv (M N : Rep k G) (p q r : ℤ) (h : p + q = r) :
    tateCohomology M p →ₗ[k] tateCohomology ((ihom M).obj N) q →ₗ[k] tateCohomology N r :=
  (cup M ((ihom M).obj N) p q r h).compr₂
    ((tateCohomologyFunctor r).map (X := M ⊗ (ihom M).obj N) (Y := N) ((ihom.ev M).app N)).hom

/-- The pairing `cupEv` is the image of the cup product under the evaluation. -/
theorem cupEv_apply (M N : Rep k G) (p q r : ℤ) (h : p + q = r) (x : tateCohomology M p)
    (y : tateCohomology ((ihom M).obj N) q) :
    cupEv M N p q r h x y =
      (tateCohomologyFunctor r).map (X := M ⊗ (ihom M).obj N) (Y := N) ((ihom.ev M).app N)
        (cup M ((ihom M).obj N) p q r h x y) :=
  (rfl)

-- Match before `Rep.ihom_obj_ρ_def` changes the implicit type of the class `H0π _ f`.
/-- **The pairing with a class of degree zero**: for an invariant `f` of `Homₖ(M, N)`, `⟨x, [f]⟩` is
the image of `x` under the map induced by the equivariant map `f : M ⟶ N`. -/
@[simp↓]
theorem cupEv_zero_right (M N : Rep k G) (f : ((ihom M).obj N).ρ.invariants) (p : ℤ)
    (x : tateCohomology M p) :
    cupEv M N p 0 p (add_zero p) x (H0π _ f) =
      (tateCohomologyFunctor p).map (Representation.linHom.invariantsEquivRepHom M N f) x := by
  rw [cupEv_apply, cup_zero_right, cupH0_H0π]
  exact (ConcreteCategory.congr_hom ((tateCohomologyFunctor p).map_comp
    (Rep.tensorInvariant M f) (evHom M N)) x).symm.trans
    (congrArg (fun φ : M ⟶ N ↦ (tateCohomologyFunctor p).map φ x)
      (Rep.tensorInvariant_comp_ihom_ev_app M N f))

/-- The pairing is natural in the second representation. -/
theorem cupEv_map_right (M : Rep k G) {N N' : Rep k G} (φ : N ⟶ N') (p q r : ℤ) (h : p + q = r)
    (x : tateCohomology M p) (y : tateCohomology ((ihom M).obj N) q) :
    cupEv M N' p q r h x ((tateCohomologyFunctor q).map ((ihom M).map φ) y) =
      (tateCohomologyFunctor r).map φ (cupEv M N p q r h x y) := by
  have hev : M ◁ (ihom M).map φ ≫ evHom M N' = evHom M N ≫ φ := (ihom.ev M).naturality φ
  have e := congrArg (tateCohomologyFunctor r).map hev
  rw [Functor.map_comp, Functor.map_comp] at e
  rw [cupEv_apply, cupEv_apply, cup_map_right]
  exact ConcreteCategory.congr_hom e _

/-- The pairing is natural in the first representation: a morphism `φ : M ⟶ M'` and precomposition
with `φ` are adjoint. -/
theorem cupEv_map_left {M M' : Rep k G} (φ : M ⟶ M') (N : Rep k G) (p q r : ℤ) (h : p + q = r)
    (x : tateCohomology M p) (y : tateCohomology ((ihom M').obj N) q) :
    cupEv M' N p q r h ((tateCohomologyFunctor p).map φ x) y =
      cupEv M N p q r h x
        ((tateCohomologyFunctor q).map ((MonoidalClosed.pre φ).app N) y) := by
  have hev : M ◁ (MonoidalClosed.pre φ).app N ≫ evHom M N = φ ▷ (ihom M').obj N ≫ evHom M' N :=
    MonoidalClosed.id_tensor_pre_app_comp_ev φ N
  have e := congrArg (tateCohomologyFunctor r).map hev
  rw [Functor.map_comp, Functor.map_comp] at e
  rw [cupEv_apply, cupEv_apply, cup_map_right, cup_map_left]
  exact (ConcreteCategory.congr_hom e _).symm

/-- The pairing is natural in both representations: for `φ : M' ⟶ M` and `ψ : N ⟶ N'`, pairing with
the image of `y` under `ℓ ↦ ψ ∘ ℓ ∘ φ` is pairing with `y` between the maps of `φ` and `ψ`. -/
theorem cupEv_map_pre_comp_ihom_map {M M' N N' : Rep k G} (φ : M' ⟶ M) (ψ : N ⟶ N')
    (p q r : ℤ) (h : p + q = r) (x : tateCohomology M' p)
    (y : tateCohomology ((ihom M).obj N) q) :
    cupEv M' N' p q r h x ((tateCohomologyFunctor q).map
        ((MonoidalClosed.pre φ).app N ≫ (ihom M').map ψ) y) =
      (tateCohomologyFunctor r).map ψ
        (cupEv M N p q r h ((tateCohomologyFunctor p).map φ x) y) :=
  (congrArg (cupEv M' N' p q r h x) (ConcreteCategory.congr_hom
    ((tateCohomologyFunctor q).map_comp ((MonoidalClosed.pre φ).app N) ((ihom M').map ψ)) y)).trans
    ((cupEv_map_right M' ψ p q r h x _).trans
      (congrArg ((tateCohomologyFunctor r).map ψ) (cupEv_map_left φ N p q r h x y).symm))

/-- **The evaluation pairing for the trivial representation is the cup product**: under the
identification `N ≅ Homₖ(k, N)`, `n ↦ (r ↦ r • n)`, the pairing `cupEv` of `H_Tateᵖ(G, k)` and
`H_Tate^q(G, N)` is the cup product followed by `k ⊗ N ≅ N`. -/
theorem cupEv_map_unitIsoSelf_inv (N : Rep k G) (p q r : ℤ) (h : p + q = r)
    (x : tateCohomology (𝟙_ (Rep k G)) p) (y : tateCohomology N q) :
    cupEv (𝟙_ (Rep k G)) N p q r h x
        ((tateCohomologyFunctor q).map (MonoidalClosed.unitIsoSelf (X := N)).inv y) =
      (tateCohomologyFunctor r).map (λ_ N).hom (cup (𝟙_ (Rep k G)) N p q r h x y) := by
  rw [cupEv_apply, cup_map_right, ← MonoidalClosed.whiskerLeft_unitIsoSelf_inv_comp_ev,
    Functor.map_comp]
  exact (ModuleCat.comp_apply _ _ _).symm

/-- **The pairing is natural along an isomorphism of groups** `e : G ≃* H`: for representations `M`
and `N` of `H`, the map along `e` carries the pairing of `x` and `y` over `G` to the pairing of
their images over `H`. Here `y` has coefficients in the restriction of `Homₖ(M, N)`, and
`MonoidHom.ihomPrecomp` reads it in `Homₖ` of the two restrictions. -/
theorem map_cupEv {H : Type u} [Group H] [Fintype H] (e : G ≃* H) (M N : Rep k H)
    (p q r : ℤ) (h : p + q = r)
    (x : tateCohomology (Rep.res (e : G →* H) M) p)
    (y : tateCohomology (Rep.res (e : G →* H) ((ihom M).obj N)) q) :
    _root_.TateCohomology.map e (Rep.isIntertwiningMap_res N (e : G →* H)).toRes r
        (cupEv (Rep.res (e : G →* H) M) (Rep.res (e : G →* H) N) p q r h x
          ((tateCohomologyFunctor q).map ((e : G →* H).ihomPrecomp (𝟙 _) N) y)) =
      cupEv M N p q r h
        (_root_.TateCohomology.map e (Rep.isIntertwiningMap_res M (e : G →* H)).toRes p x)
        (_root_.TateCohomology.map e
          (Rep.isIntertwiningMap_res ((ihom M).obj N) (e : G →* H)).toRes q y) := by
  have hM := Rep.isIntertwiningMap_res M (e : G →* H)
  have hH := Rep.isIntertwiningMap_res ((ihom M).obj N) (e : G →* H)
  -- Precomposition with the identity and evaluation over `G` is evaluation over `H`. On a pure
  -- tensor `m ⊗ₜ ℓ` both sides are `ℓ m`: the first factor unfolds by definition to the value at
  -- `m` of `ihomPrecomp (𝟙 _) ℓ`.
  have hev (m : M) (ℓ : M →ₗ[k] N) :
      (Rep.res (e : G →* H) M ◁ (e : G →* H).ihomPrecomp (𝟙 _) N ≫
        (ihom.ev (Rep.res (e : G →* H) M)).app (Rep.res (e : G →* H) N)).hom (m ⊗ₜ[k] ℓ) =
          ((ihom.ev M).app N).hom (m ⊗ₜ[k] ℓ) :=
    (e : G →* H).ihomPrecomp_hom_apply (𝟙 _) N ℓ m
  -- `hnat` is the naturality of the evaluation along `e`, applied to the cup product over `G`.
  have hnat := ConcreteCategory.congr_hom (tateCohomologyFunctor_map_comp_map_toRes
    (M := Rep.res (e : G →* H) M ⊗ Rep.res (e : G →* H) ((ihom M).obj N))
    (N := M ⊗ (ihom M).obj N) (hM.tensor hH) (Rep.isIntertwiningMap_res N (e : G →* H))
    (Rep.res (e : G →* H) M ◁ (e : G →* H).ihomPrecomp (𝟙 _) N ≫
      (ihom.ev (Rep.res (e : G →* H) M)).app (Rep.res (e : G →* H) N)) ((ihom.ev M).app N)
    (TensorProduct.ext' hev) r)
    (cup _ _ p q r h x y)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, map_cup_toRes hM hH] at hnat
  rw [cupEv_apply M N]
  refine Eq.trans (congrArg _ ?_) hnat
  -- Move `ihomPrecomp` out of the cup product by naturality in the second factor, and join it with
  -- the evaluation. The representations agree only by definition here, so `rw` finds no match.
  exact ((cupEv_apply _ _ _ _ _ _ _ _).trans (congrArg _ (cup_map_right _ _ _ _ _ _ _))).trans
    (ConcreteCategory.congr_hom ((tateCohomologyFunctor r).map_comp _ _) _).symm

/-! ### The connecting maps of a sequence and of its dual -/

/- Proof of `cupEv_δ_left` for `S : 0 → M₁ → M₂ → M₃ → 0` with dual `S'`. Both sides come from
`z = x ∪ y` in `Ĥⁿ(G, M₃ ⊗ Homₖ(M₁, N))`, through the connecting maps of `S ⊗ Homₖ(M₁, N)` and of
`M₃ ⊗ S'`. After evaluation, the two images of `z` in `Ĥⁿ⁺¹(G, N)` are opposite to each other
(`map_ihom_ev_app_δ_add_map_ihom_ev_app_δ_eq_zero`). -/

/-- The pairing with a connecting map in the first variable, through the cup product in
`M₃ ⊗ Homₖ(M₁, N)`. -/
private theorem cupEv_δ_left_eq_map {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {r : S.X₂.V →ₗ[k] S.X₁.V} (hr : Function.LeftInverse r S.f.hom) (N : Rep k G)
    (h₂ : (S.map (tensorRight ((ihom S.X₁).obj N))).ShortExact) {p q : ℤ}
    (x : tateCohomology S.X₃ p) (y : tateCohomology ((ihom S.X₁).obj N) q) :
    cupEv S.X₁ N (p + 1) q (p + q + 1) (by omega) (_root_.TateCohomology.δ hS p x) y =
      (tateCohomologyFunctor (p + q + 1)).map (evHom S.X₁ N) (_root_.TateCohomology.δ h₂ (p + q)
        (cup S.X₃ ((ihom S.X₁).obj N) p q (p + q) rfl x y)) := by
  have e := δ_cup_of_leftInverse hS hr ((ihom S.X₁).obj N) (rfl : p + q = p + q) x y
  rw [cupEv_apply]
  exact congrArg ((tateCohomologyFunctor (p + q + 1)).map (evHom S.X₁ N)) e.symm

/-- The pairing with a connecting map of the dual sequence in the second variable, through the cup
product in `M₃ ⊗ Homₖ(M₁, N)`. -/
private theorem cupEv_δ_right_eq_map {S : ShortComplex (Rep k G)}
    {s : S.X₃.V →ₗ[k] S.X₂.V} (hs : Function.RightInverse s S.g.hom) (N : Rep k G)
    (hS' : (S.ihomShortComplex N).ShortExact)
    (h₁ : ((S.ihomShortComplex N).map (tensorLeft S.X₃)).ShortExact) {p q : ℤ}
    (x : tateCohomology S.X₃ p) (y : tateCohomology ((ihom S.X₁).obj N) q) :
    cupEv S.X₃ N p (q + 1) (p + q + 1) (by omega) x (_root_.TateCohomology.δ hS' q y) =
      p.negOnePow • (tateCohomologyFunctor (p + q + 1)).map (evHom S.X₃ N)
        (_root_.TateCohomology.δ h₁ (p + q)
          (cup S.X₃ ((ihom S.X₁).obj N) p q (p + q) rfl x y)) :=
  (congrArg ((tateCohomologyFunctor (p + q + 1)).map (evHom S.X₃ N))
    (cup_δ_of_leftInverse S.X₃ hS' (leftInverse_pre S.g N hs) rfl x y)).trans
      (map_zsmul_unit _ _ _)

/-- **The connecting maps of a sequence and of its dual are adjoint up to sign.** For a short exact
sequence `0 → M₁ → M₂ → M₃ → 0` whose first map has a `k`-linear retraction, `x` of degree `p` in
`M₃` and `y` of degree `q` in `Homₖ(M₁, N)`, `⟨δ x, y⟩ = -(-1)ᵖ ⟨x, δ y⟩`, where the second `δ` is
the connecting map of the dual sequence
`0 → Homₖ(M₃, N) → Homₖ(M₂, N) → Homₖ(M₁, N) → 0`, which is short exact by
`CategoryTheory.ShortComplex.Exact.rep_ihomShortComplex_shortExact_of_leftInverse`. -/
theorem cupEv_δ_left {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {r : S.X₂.V →ₗ[k] S.X₁.V} (hr : Function.LeftInverse r S.f.hom) (N : Rep k G)
    {p q n : ℤ} (h : p + 1 + q = n) (x : tateCohomology S.X₃ p)
    (y : tateCohomology ((ihom S.X₁).obj N) q) :
    cupEv S.X₁ N (p + 1) q n h (_root_.TateCohomology.δ hS p x) y =
      (-p.negOnePow) • cupEv S.X₃ N p (q + 1) n (by omega) x (_root_.TateCohomology.δ
        (haveI := hS.epi_g; hS.exact.rep_ihomShortComplex_shortExact_of_leftInverse N hr) q y) := by
  obtain rfl : n = p + q + 1 := by omega
  have := hS.epi_g
  have hS' := hS.exact.rep_ihomShortComplex_shortExact_of_leftInverse N hr
  have := hS'.epi_g
  obtain ⟨s, hs, -⟩ := hS.exact.rep_exists_rightInverse_of_leftInverse hr
  have h₁ : ((S.ihomShortComplex N).map (tensorLeft S.X₃)).ShortExact :=
    shortExact_map_tensorLeft_of_leftInverse hS'.exact S.X₃ (leftInverse_pre S.g N hs)
  have h₂ : (S.map (tensorRight ((ihom S.X₁).obj N))).ShortExact :=
    shortExact_map_tensorRight_of_leftInverse hS.exact _ hr
  have hε : ∀ t : tateCohomology N (p + q + 1), (-p.negOnePow) • p.negOnePow • t = -t := fun t ↦ by
    rw [Units.neg_smul, Int.negOnePow_smul_negOnePow_smul]
  exact (cupEv_δ_left_eq_map hS hr N h₂ x y).trans <|
    (eq_neg_of_add_eq_zero_right
        (map_ihom_ev_app_δ_add_map_ihom_ev_app_δ_eq_zero hS hr N (p + q) h₁ h₂ _)).trans <|
      (hε _).symm.trans (congrArg ((-p.negOnePow) • ·)
        (cupEv_δ_right_eq_map hs N hS' h₁ x y).symm)

end TauCeti.TateCohomology
