/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Product
public import TauCeti.RepresentationTheory.Rep.Ihom
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Delta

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
* `TauCeti.TateCohomology.cupEv_map_left`, `TauCeti.TateCohomology.cupEv_map_right`: naturality in
  `M` and in `N`.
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
  have hev : Rep.tensorInvariant M f ≫ evHom M N =
      Representation.linHom.invariantsEquivRepHom M N f :=
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext <|
      Rep.tensorInvariant_comp_ihom_ev_app_hom_apply M N f
  rw [cupEv_apply, cup_zero_right, cupH0_H0π]
  exact (ConcreteCategory.congr_hom ((tateCohomologyFunctor p).map_comp
    (Rep.tensorInvariant M f) (evHom M N)) x).symm.trans
    (congrArg (fun φ : M ⟶ N ↦ (tateCohomologyFunctor p).map φ x) hev)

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

/-! ### The connecting maps of a sequence and of its dual -/

/- Proof of `cupEv_δ_left` for `S : 0 → M₁ → M₂ → M₃ → 0` with dual `S'`. Both sides come from
`z = x ∪ y` in `Ĥⁿ(G, M₃ ⊗ Homₖ(M₁, N))`, through the connecting maps of `S ⊗ Homₖ(M₁, N)` and of
`M₃ ⊗ S'`. The kernel sequence of `M₂ ⊗ Homₖ(M₂, N) → M₃ ⊗ Homₖ(M₁, N)` maps to both sequences, and
on its kernel the evaluation of `M₂` is the sum of those of `M₁` and `M₃`
(`ShortComplex.Exact.rep_comp_ihom_ev_app_add_comp_ihom_ev_app`). So the two images of `z` in
`Ĥⁿ⁺¹(G, N)` are opposite to each other (`map_δ_add_map_δ_eq_zero`). -/

/-- The connecting maps of `M₃ ⊗ S'` and of `S ⊗ Homₖ(M₁, N)`, followed by the evaluations, are
opposite to each other. -/
private theorem map_evHom_δ_add_map_evHom_δ {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {r : S.X₂.V →ₗ[k] S.X₁.V} (hr : Function.LeftInverse r S.f.hom) (N : Rep k G) (n : ℤ)
    (h₁ : ((S.ihomShortComplex N).map (tensorLeft S.X₃)).ShortExact)
    (h₂ : (S.map (tensorRight ((ihom S.X₁).obj N))).ShortExact)
    (z : tateCohomology (S.X₃ ⊗ (ihom S.X₁).obj N) n) :
    (tateCohomologyFunctor (n + 1)).map (evHom S.X₃ N) (_root_.TateCohomology.δ h₁ n z) +
      (tateCohomologyFunctor (n + 1)).map (evHom S.X₁ N) (_root_.TateCohomology.δ h₂ n z) = 0 := by
  have := hS.epi_g
  let U := S.ihomShortComplex N
  have : Epi (S.g ▷ U.X₂) := (shortExact_map_tensorRight_of_leftInverse hS.exact U.X₂ hr).epi_g
  have : Epi (S.X₃ ◁ U.g) := h₁.epi_g
  have := h₁.mono_f
  have := h₂.mono_f
  let P : S.X₂ ⊗ U.X₂ ⟶ S.X₃ ⊗ U.X₃ := S.g ▷ U.X₂ ≫ S.X₃ ◁ U.g
  have : Epi P := epi_comp _ _
  let R := ShortComplex.kernelSequence P
  let a : R ⟶ U.map (tensorLeft S.X₃) := ShortComplex.homMk
    (h₁.exact.lift (R.f ≫ S.g ▷ U.X₂) ((Category.assoc _ _ _).trans R.zero))
    (S.g ▷ U.X₂) (𝟙 _) (h₁.exact.lift_f _ _) (Category.comp_id _).symm
  let b : R ⟶ S.map (tensorRight U.X₃) := ShortComplex.homMk
    (h₂.exact.lift (R.f ≫ S.X₂ ◁ U.g) ((Category.assoc _ _ _).trans
      ((congrArg (R.f ≫ ·) (whisker_exchange S.g U.g)).trans R.zero)))
    (S.X₂ ◁ U.g) (𝟙 _) (h₂.exact.lift_f _ _)
    ((whisker_exchange S.g U.g).trans (Category.comp_id _).symm)
  -- `a.τ₃` and `b.τ₃` are identities by construction.
  have hz : (tateCohomologyFunctor n).map (𝟙 (S.X₃ ⊗ (ihom S.X₁).obj N)) z = z :=
    ConcreteCategory.congr_hom ((tateCohomologyFunctor n).map_id _) z
  exact map_δ_add_map_δ_eq_zero (TauCeti.kernelSequence_shortExact P) h₁ h₂ a b
    (evHom S.X₃ N) (evHom S.X₁ N) (evHom S.X₂ N)
    (hS.exact.rep_comp_ihom_ev_app_add_comp_ihom_ev_app hr N R.f
      a.τ₁ b.τ₁ a.comm₁₂ b.comm₁₂) n hz hz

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
    (eq_neg_of_add_eq_zero_right (map_evHom_δ_add_map_evHom_δ hS hr N (p + q) h₁ h₂ _)).trans <|
      (hε _).symm.trans (congrArg ((-p.negOnePow) • ·)
        (cupEv_δ_right_eq_map hs N hS' h₁ x y).symm)

end TauCeti.TateCohomology
