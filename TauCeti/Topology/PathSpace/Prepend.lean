/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Homotopy.HSpaces
public import Mathlib.Topology.Homotopy.Product
public import TauCeti.Topology.Homotopy.Path

/-!
# Prepending a path to the paths of the unit interval

For a fixed path `α` from `x` to `y`, concatenation `γ ↦ α.trans γ` is a continuous map
`Path.prepend α z` from the compact-open space of paths from `y` to `z` to that of paths from
`x` to `z`. Up to homotopy of maps between path spaces, prepending is associative, unital and
depends only on the path-homotopy class of `α`, each homotopy being continuous in the path `γ`.
Consequently prepending `α` is a homotopy equivalence `Path.prependHomotopyEquiv`, with homotopy
inverse prepending the reversed path `α.symm`. Taking `z = y` identifies the loop space `Ω X y`
with the space of paths from `x` to `y`, after choosing `α`. No such identification is canonical:
it depends on the chosen path.

This is the unit-interval counterpart of `TauCeti.MoorePathBetween.prependHomotopyEquiv` for
Moore paths. Unlike the Moore model, concatenation on the unit interval is associative and
unital only up to reparametrization, so the homotopies here are reparametrizations
(`Path.reparamHomotopy`) and Serre's delay homotopy `Path.delayReflLeft`.

## Main definitions

* `Path.prepend α z`: the continuous map `γ ↦ α.trans γ`.
* `Path.reparamHomotopy`, `Path.reparamHomotopy_continuous_family`: the straight-line homotopy from
  the identity of a path space to a reparametrization, and its continuity for path families with
  varying endpoints.
* `Path.transAssocHomotopy`: the associativity homotopy of concatenation, continuous in the
  three paths.
* `Path.Homotopic.cast_map_reparam`: reparametrizing every loop of a loop of loops does not change
  its homotopy class.
* `Path.Homotopic.Quotient.cast_map_trans_prod_refl` and
  `Path.Homotopic.Quotient.cast_map_trans_refl_prod`: concatenating every loop of a loop of loops
  with the constant loop does not change its class.
* `Path.prependHomotopyEquiv α z`: `Path y z ≃ₕ Path x z`, with inverse prepending `α.symm`.
* `Path.joined_prependHomotopyEquiv_refl`: prepending `α` to the constant path lands in the path
  component of `α`.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter III.
-/

public noncomputable section

open unitInterval ContinuousMap

namespace Path

variable {X : Type*} [TopologicalSpace X] {w x y z : X}

/-- Serre's left delay is continuous for a family of paths with varying endpoints. -/
theorem delayReflLeft_continuous_family {A : Type*} [TopologicalSpace A]
    {a b : A → X} (γ : ∀ q, Path (a q) (b q)) (hγ : Continuous ↿γ)
    (s : C(A, I)) : Continuous ↿fun q ↦ delayReflLeft (s q) (γ q) :=
  -- The delay is evaluation at the reflected Serre reparametrization; this also works when
  -- the endpoints vary, where continuity in a single fixed native path space does not apply.
  hγ.comp (by fun_prop : Continuous fun q : A × I ↦ (q.1, σ (qRight (σ q.2, s q.1))))

/-- Serre's right delay of a path evaluates the path at the reparametrization `qRight`. -/
theorem delayReflRight_apply (θ : I) (γ : Path x y) (t : I) :
    delayReflRight θ γ t = γ (qRight (t, θ)) :=
  rfl

/-- Serre's left delay of a path evaluates the path at the reflected reparametrization
`qRight`. -/
theorem delayReflLeft_apply (θ : I) (γ : Path x y) (t : I) :
    delayReflLeft θ γ t = γ (σ (qRight (σ t, θ))) :=
  rfl

/-- The product of the H-space structure of the loop space `Path x x` is concatenation. -/
@[simp]
theorem hmul_eq_trans (γ₁ γ₂ : Path x x) : HSpace.hmul (γ₁, γ₂) = γ₁.trans γ₂ :=
  (rfl)

/-! ### Reparametrizing the paths of a path space -/

/-- Reparametrizing by a fixed endpoint-preserving map `f : I → I` is continuous on the
compact-open space of paths. -/
@[fun_prop]
theorem continuous_reparam {f : I → I} (hf : Continuous f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    Continuous fun γ : Path x y ↦ γ.reparam f hf hf₀ hf₁ :=
  continuous_uncurry_iff.mp <| continuous_fst.eval (hf.comp continuous_snd)

/-- The straight-line homotopy `Path.Homotopy.reparam` from a path to its reparametrization by
`f` evaluates the path at the convex combination `(1 - s) t + s f(t)`. -/
theorem Homotopy.reparam_apply (γ : Path x y) {f : I → I} (hf : Continuous f) (hf₀ : f 0 = 0)
    (hf₁ : f 1 = 1) (q : I × I) :
    Homotopy.reparam γ f hf hf₀ hf₁ q = γ.extend (σ q.1 * q.2 + q.1 * f q.2) := by
  have h : (σ q.1 : ℝ) * q.2 + q.1 * f q.2 ∈ I := by
    simpa only [smul_eq_mul] using
      convex_Icc _ _ q.2.property (f q.2).property (nonneg (σ q.1)) (nonneg q.1) (by simp)
  rw [extend_apply _ h]
  rfl

/-- The straight-line homotopy from the identity of the path space to reparametrization by `f`,
evaluating `Path.Homotopy.reparam γ f` at each time. It is continuous in the path. -/
def reparamHomotopy (f : I → I) (hf : Continuous f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    ContinuousMap.Homotopy (ContinuousMap.id (Path x y))
      ⟨fun γ ↦ γ.reparam f hf hf₀ hf₁, by fun_prop⟩ where
  toFun q := (Homotopy.reparam q.2 f hf hf₀ hf₁).eval q.1
  continuous_toFun := continuous_uncurry_iff.mp <|
    (continuous_snd.comp continuous_fst).eval <| by fun_prop
  map_zero_left γ := by simp
  map_one_left γ := by simp

@[simp]
theorem reparamHomotopy_apply (f : I → I) (hf : Continuous f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1)
    (s : I) (γ : Path x y) :
    reparamHomotopy f hf hf₀ hf₁ (s, γ) = (Homotopy.reparam γ f hf hf₀ hf₁).eval s := (rfl)

/-- Reparametrizing a continuously varying family of paths with varying endpoints by a fixed
endpoint-preserving map `f : I → I` varies continuously with a continuous homotopy parameter
`s : A → I`. -/
theorem reparamHomotopy_continuous_family {A : Type*} [TopologicalSpace A]
    {a b : A → X} (γ : ∀ q, Path (a q) (b q)) (hγ : Continuous ↿γ)
    {s : A → I} (hs : Continuous s)
    {f : I → I} (hf : Continuous f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    Continuous ↿fun q : A ↦
      (Homotopy.reparam (γ q) f hf hf₀ hf₁).eval (s q) :=
  -- `Path.Homotopy.reparam (γ q)` factors through `γ q` applied to the reparametrization homotopy
  -- of the identity path on `I`; this applies even when the endpoints vary with `q`.
  hγ.comp (continuous_fst.prodMk <|
    (Homotopy.reparam ⟨ContinuousMap.id I, rfl, rfl⟩ f hf hf₀ hf₁).continuous.comp
      ((hs.comp continuous_fst).prodMk continuous_snd))

/-- Every reparametrization homotopy fixes the constant path. -/
@[simp]
theorem Homotopy.reparam_refl_eval (f : I → I) (hf : Continuous f) (hf₀ : f 0 = 0)
    (hf₁ : f 1 = 1) (s : I) :
    (Homotopy.reparam (Path.refl x) f hf hf₀ hf₁).eval s = Path.refl x := by
  -- `Path.Homotopy.reparam` evaluates its path, here the constant path, at a convex combination.
  ext
  rfl

/-- The reparametrization of `[0, 1]` taking `γ₁ ⬝ (γ₂ ⬝ γ₃)` to `(γ₁ ⬝ γ₂) ⬝ γ₃`
(`Path.Homotopy.trans_assoc_reparam`), as a map of the unit interval. -/
def transAssocReparam (t : I) : I :=
  ⟨Homotopy.transAssocReparamAux t, Homotopy.transAssocReparamAux_mem_I t⟩

@[simp]
theorem coe_transAssocReparam (t : I) :
    (transAssocReparam t : ℝ) = Homotopy.transAssocReparamAux t :=
  (rfl)

@[fun_prop]
theorem continuous_transAssocReparam : Continuous transAssocReparam :=
  Homotopy.continuous_transAssocReparamAux.subtype_mk _

@[simp]
theorem transAssocReparam_zero : transAssocReparam 0 = 0 :=
  Subtype.ext Homotopy.transAssocReparamAux_zero

@[simp]
theorem transAssocReparam_one : transAssocReparam 1 = 1 :=
  Subtype.ext Homotopy.transAssocReparamAux_one

/-- **The associativity homotopy of concatenation.** The straight-line homotopy, continuous in
the three paths, from `γ₁ ⬝ (γ₂ ⬝ γ₃)` to `(γ₁ ⬝ γ₂) ⬝ γ₃`: the second is the first
reparametrized by a map of `[0, 1]` that does not depend on the paths
(`Path.Homotopy.trans_assoc_reparam`), and the homotopy moves along the segments to this
reparametrization (`Path.reparamHomotopy`). -/
def transAssocHomotopy (w x y z : X) :
    ContinuousMap.Homotopy
      (⟨fun γ : Path w x × Path x y × Path y z => γ.1.trans (γ.2.1.trans γ.2.2),
        continuous_fst.path_trans (continuous_fst.comp continuous_snd |>.path_trans
          (continuous_snd.comp continuous_snd))⟩ : C(_, Path w z))
      ⟨fun γ : Path w x × Path x y × Path y z => (γ.1.trans γ.2.1).trans γ.2.2,
        (continuous_fst.path_trans (continuous_fst.comp continuous_snd)).path_trans
          (continuous_snd.comp continuous_snd)⟩ :=
  ((reparamHomotopy transAssocReparam continuous_transAssocReparam transAssocReparam_zero
      transAssocReparam_one).compContinuousMap _).cast
    (ContinuousMap.id_comp _)
    (ContinuousMap.ext fun γ ↦ (Homotopy.trans_assoc_reparam γ.1 γ.2.1 γ.2.2).symm)

@[simp]
theorem transAssocHomotopy_apply (s : I) (γ : Path w x × Path x y × Path y z) :
    transAssocHomotopy w x y z (s, γ) =
      reparamHomotopy transAssocReparam continuous_transAssocReparam transAssocReparam_zero
        transAssocReparam_one (s, γ.1.trans (γ.2.1.trans γ.2.2)) :=
  (rfl)

/-- Reparametrizing every loop of a loop `L` at the constant loop in `Ω X x` by the same map `f`
does not change the homotopy class of `L`: `reparamHomotopy` acts on all loops at once and fixes
the constant loop. -/
theorem Homotopic.cast_map_reparam (L : Path (Path.refl x) (Path.refl x)) {f : I → I}
    (hf : Continuous f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    ((L.map (continuous_reparam hf hf₀ hf₁)).cast (refl_reparam hf hf₀ hf₁).symm
      (refl_reparam hf hf₀ hf₁).symm).Homotopic L :=
  Homotopic.symm ⟨{
    toFun p := reparamHomotopy f hf hf₀ hf₁ (p.1, L p.2)
    continuous_toFun := (reparamHomotopy f hf hf₀ hf₁).continuous.comp
      (continuous_fst.prodMk (L.continuous.comp continuous_snd))
    map_zero_left s := by simp
    map_one_left s := by simp
    prop' r s hs := by
      -- At the ends `L` is the constant loop. Keeping `reparamHomotopy` folded, `simp` reduces
      -- the goal to `reparamHomotopy f hf hf₀ hf₁ (r, refl x) = refl x`: every reparametrization
      -- fixes the constant loop.
      have h : reparamHomotopy f hf hf₀ hf₁ (r, Path.refl x) = Path.refl x :=
        Homotopy.reparam_refl_eval f hf hf₀ hf₁ r
      rcases hs with rfl | rfl <;> simpa [-reparamHomotopy_apply] using h }⟩

/-- Concatenating every loop of a loop of loops `L` at the constant loop with the constant loop
does not change its homotopy class. -/
@[simp]
theorem Homotopic.Quotient.cast_map_trans_prod_refl
    (L : Homotopic.Quotient (Path.refl x) (Path.refl x)) :
    ((Homotopic.prod L (Homotopic.Quotient.refl (Path.refl x))).map
      ⟨fun ρ : Path x x × Path x x => ρ.1.trans ρ.2, continuous_trans⟩).cast
        refl_trans_refl.symm refl_trans_refl.symm = L := by
  induction L using Homotopic.Quotient.ind with
  | mk L =>
    rw [← Homotopic.Quotient.mk_refl, Homotopic.prod_lift,
      ← Homotopic.Quotient.mk_map, ← Homotopic.Quotient.mk_cast]
    refine Homotopic.Quotient.eq.2 ?_
    convert Homotopic.cast_map_reparam L
      (f := fun t =>
        ⟨Homotopy.transReflReparamAux t, Homotopy.transReflReparamAux_mem_I t⟩)
      (by fun_prop) (Subtype.ext Homotopy.transReflReparamAux_zero)
      (Subtype.ext Homotopy.transReflReparamAux_one) using 1
    ext s : 2
    exact Homotopy.trans_refl_reparam (L s)

/-- Concatenating the constant loop with every loop of a loop of loops `L` at the constant loop
does not change its homotopy class. -/
@[simp]
theorem Homotopic.Quotient.cast_map_trans_refl_prod
    (L : Homotopic.Quotient (Path.refl x) (Path.refl x)) :
    ((Homotopic.prod (Homotopic.Quotient.refl (Path.refl x)) L).map
      ⟨fun ρ : Path x x × Path x x => ρ.1.trans ρ.2, continuous_trans⟩).cast
        refl_trans_refl.symm refl_trans_refl.symm = L := by
  induction L using Homotopic.Quotient.ind with
  | mk L =>
    rw [← Homotopic.Quotient.mk_refl, Homotopic.prod_lift,
      ← Homotopic.Quotient.mk_map, ← Homotopic.Quotient.mk_cast]
    refine Homotopic.Quotient.eq.2 ?_
    convert Homotopic.cast_map_reparam L
      (f := fun t => Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1))
      (by fun_prop) (Subtype.ext (by norm_num)) (Subtype.ext (by norm_num)) using 1
    ext s : 2
    exact refl_trans_eq_reparam (L s)

/-! ### Prepending a path -/

/-- Prepending a fixed path `α` from `x` to `y`, as a continuous map from the paths from `y` to
`z` to the paths from `x` to `z`. -/
def prepend (α : Path x y) (z : X) : C(Path y z, Path x z) :=
  ⟨α.trans, by fun_prop⟩

@[simp]
theorem prepend_apply (α : Path x y) (γ : Path y z) : prepend α z γ = α.trans γ := (rfl)

/-- Prepending `q` and then `p` is homotopic to prepending `p.trans q`. -/
theorem homotopic_prepend_comp_prepend (p : Path w x) (q : Path x y) (z : X) :
    ((prepend p z).comp (prepend q z)).Homotopic (prepend (p.trans q) z) :=
  ⟨((transAssocHomotopy w x y z).compContinuousMap ⟨fun γ ↦ (p, q, γ), by fun_prop⟩).cast
    (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl)⟩

/-- Prepending depends only on the path-homotopy class of the prepended path. -/
theorem Homotopic.prepend {p p' : Path x y} (h : p.Homotopic p') (z : X) :
    (prepend p z).Homotopic (prepend p' z) := by
  obtain ⟨F⟩ := h
  have hF : Continuous F.eval := continuous_uncurry_iff.mp F.continuous
  exact ⟨{
    toFun q := (F.eval q.1).trans q.2
    continuous_toFun := (hF.comp continuous_fst).path_trans continuous_snd
    map_zero_left γ := by simp
    map_one_left γ := by simp }⟩

/-- Prepending a constant path is homotopic to the identity, by Serre's delay homotopy. -/
theorem homotopic_prepend_refl (x z : X) :
    (prepend (refl x) z).Homotopic (ContinuousMap.id (Path x z)) :=
  ⟨{ toFun q := delayReflLeft q.1 q.2
     continuous_toFun := continuous_delayReflLeft
     map_zero_left γ := delayReflLeft_zero γ
     map_one_left γ := delayReflLeft_one γ }⟩

/-- Prepending a path is a homotopy equivalence, with homotopy inverse prepending its
reversal. -/
def prependHomotopyEquiv (α : Path x y) (z : X) : Path y z ≃ₕ Path x z where
  toFun := prepend α z
  invFun := prepend α.symm z
  left_inv := (homotopic_prepend_comp_prepend α.symm α z).trans <|
    (Homotopic.prepend ⟨(Homotopy.reflSymmTrans α).symm⟩ z).trans (homotopic_prepend_refl y z)
  right_inv := (homotopic_prepend_comp_prepend α α.symm z).trans <|
    (Homotopic.prepend ⟨(Homotopy.reflTransSymm α).symm⟩ z).trans (homotopic_prepend_refl x z)

@[simp]
theorem prependHomotopyEquiv_apply (α : Path x y) (γ : Path y z) :
    prependHomotopyEquiv α z γ = α.trans γ := (rfl)

@[simp]
theorem prependHomotopyEquiv_symm_apply (α : Path x y) (γ : Path x z) :
    (prependHomotopyEquiv α z).symm γ = α.symm.trans γ := (rfl)

/-- Prepending `α` to the constant path gives a path joined to `α` in the path space, through
the reparametrization of `α.trans (refl y)` back to `α`. -/
theorem joined_prependHomotopyEquiv_refl (α : Path x y) :
    Joined (prependHomotopyEquiv α y (refl y)) α := by
  rw [prependHomotopyEquiv_apply, Homotopy.trans_refl_reparam]
  exact ⟨((reparamHomotopy _ (by fun_prop) (Subtype.ext Homotopy.transReflReparamAux_zero)
    (Subtype.ext Homotopy.transReflReparamAux_one)).evalAt α).symm⟩

end Path
