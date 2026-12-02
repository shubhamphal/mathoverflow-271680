module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.UrysohnsLemma

/-!
# Disproof of MathOverflow 271680: A Complete, Metrizable, Non-Compact Bohr-Compact Abelian Group

Source: https://mathoverflow.net/questions/271680 (Taras Banakh, *"Is an Abelian topological group
compact if it is complete and Bohr-compact?"*, June 2017)

A topological group `G` is called *Bohr-compact* if it admits an injective continuous homomorphism
into a compact Hausdorff topological group and every continuous homomorphism from `G` into a
compact Hausdorff topological group has compact image (equivalently, its Bohr topology — the
finest precompact group topology coarser than the topology of `G` — is compact and Hausdorff).
Taras Banakh asked whether every (complete) Bohr-compact Abelian topological group is compact,
remarking that any counterexample must fail to be locally K-analytic.

## Main Results

1. **Pontryagin character separation for compact Boolean groups (`exists_continuous_char_ne_one`)**:
   In any compact Hausdorff commutative topological group `L` of exponent `2` (`x * x = 1`),
   continuous characters `L →* TwoGrp` into the discrete two-element group separate points. We
   prove this completely from first principles in every universe `Type u` by passing to a
   second-countable compact Hausdorff quotient `Q = L ⧸ N`, forming the symmetric Haar convolution
   operator on `L²(Q, μ)`, applying Arzela-Ascoli and the spectral theorem for compact self-adjoint
   operators, and simultaneously diagonalizing the commuting translation involutions on a
   finite-dimensional nonzero eigenspace.

2. **Explicit complete metrizable counterexample (`mathoverflow_271680`)**:
   The answer to Banakh's problem is **no**, in every universe
   `Type u`. Equip the Boolean product group `G₀ = ∀ n : ℕ, Fin (n + 1) → TwoGrp` with the
   translation-invariant supremum block-Hamming metric
   `d(x, y) = ⨆ n : ℕ, |{i : Fin (n + 1) | x n i ≠ y n i}| / (n + 1)`.
   Then `G = ULift.{u} G₀` is a complete, metrizable, Hausdorff Abelian topological group of
   exponent `2` that is:
   - **Bohr-compact** (even against compact Hausdorff target groups `K : Type v` in every universe
     `v`): the identity map `(G, d) →* (G, τ_prod)` onto the compact Hausdorff product topology is
     continuous and bijective, and every continuous homomorphism `h : (G, d) →* K` into any compact
     Hausdorff topological group `K` is automatically `τ_prod`-continuous (via modular residue-class
     block-splitting combined with Boolean character separation on `closure (range h)`), hence has
     compact image;
   - **not compact** (and in fact **nowhere separable**, `not_isSeparable_ball`): every open ball
     `Metric.ball 1 r` (`0 < r`) contains a continuum-indexed uniformly discrete family, explaining
     how `(G, d)` evades Banakh's local K-analyticity barrier without any non-constructive Choice
     pathology;
   - **compatible with `τ_prod`** (`continuous_circle_char_iff`): `(G, d)` and `(G, τ_prod)` share
     the exact same continuous `Circle`-valued characters, showing that local quasi-convexity
     cannot be dropped in the Chasco-Martin-Peinador-Tarieladze (1999) Mackey theorem for compact
     Abelian groups, while the quotient by the closed separable vanishing-weight subgroup is
     connected (`vanishingQuotient_connectedSpace`) and minimally almost periodic
     (`vanishingQuotient_minAP`).
-/

@[expose] public section

namespace Mathoverflow271680

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal RealInnerProductSpace

universe u v

/-- `G` is Bohr-compact: it has an injective continuous homomorphism into a compact Hausdorff
group, and every continuous homomorphism from `G` into a compact Hausdorff group has compact
image. -/
def BohrCompact (G : Type u) [CommGroup G] [TopologicalSpace G] : Prop :=
  (∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
      (_ : CompactSpace H) (_ : T2Space H) (h : G →* H),
      Continuous h ∧ Function.Injective h) ∧
  ∀ (K : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [T2Space K] (h : G →* K), Continuous h → IsCompact (Set.range h)

/-- `G` is complete: every Cauchy filter of the group uniformity converges. -/
def IsCompleteGroup (G : Type u) [CommGroup G] [TopologicalSpace G] : Prop :=
  ∀ F : Filter G, F.NeBot →
    (∀ U ∈ nhds (1 : G), ∃ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, x⁻¹ * y ∈ U) →
    ∃ x : G, F ≤ nhds x

/-- The discrete multiplicative two-element group `{1, neg}`, backed by `Bool` under `xor`. -/
structure TwoGrp : Type where
  /-- Underlying Boolean bit (`false` for `1`, `true` for the non-identity element). -/
  bit : Bool
  deriving DecidableEq

namespace TwoGrp

/-- The unique non-identity element of `TwoGrp`. -/
def neg : TwoGrp := ⟨true⟩

instance : CommGroup TwoGrp where
  one := ⟨false⟩
  mul a b := ⟨xor a.bit b.bit⟩
  inv a := a
  div a b := ⟨xor a.bit b.bit⟩
  div_eq_mul_inv _ _ := rfl
  one_mul a := by cases a with | mk b => cases b <;> rfl
  mul_one a := by cases a with | mk b => cases b <;> rfl
  mul_assoc a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      cases a <;> cases b <;> cases c <;> rfl
  inv_mul_cancel a := by cases a with | mk b => cases b <;> rfl
  mul_comm a b := by
    cases a with | mk a => cases b with | mk b => cases a <;> cases b <;> rfl

instance : TopologicalSpace TwoGrp := ⊥

instance : DiscreteTopology TwoGrp := ⟨rfl⟩

instance : Finite TwoGrp :=
  Finite.of_equiv Bool
    { toFun := TwoGrp.mk
      invFun := TwoGrp.bit
      left_inv := fun _ => rfl
      right_inv := fun a => by cases a; rfl }

instance : CompactSpace TwoGrp := Finite.compactSpace

instance : T2Space TwoGrp := DiscreteTopology.toT2Space

instance : IsTopologicalGroup TwoGrp where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

lemma dichotomy (a : TwoGrp) : a = 1 ∨ a = neg := by
  rcases a with ⟨_ | _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma neg_ne_one : (neg : TwoGrp) ≠ 1 := fun h => Bool.noConfusion (congr_arg TwoGrp.bit h)

@[simp] lemma mul_self (a : TwoGrp) : a * a = 1 := by
  cases a with | mk b => cases b <;> rfl

@[simp] lemma inv_eq_self (a : TwoGrp) : a⁻¹ = a := rfl

@[simp] lemma neg_mul_one : (neg : TwoGrp) * 1 = neg := rfl
@[simp] lemma one_mul_neg : (1 : TwoGrp) * neg = neg := rfl

/-- The real sign character `TwoGrp → ℝ` sending `1 ↦ 1` and `neg ↦ -1`. -/
def sign (a : TwoGrp) : ℝ :=
  if a.bit then -1 else 1

@[simp] lemma sign_one : sign 1 = 1 := rfl
@[simp] lemma sign_neg : sign neg = -1 := rfl

lemma sign_injective : Injective sign := by
  intro a b hab
  rcases dichotomy a with rfl | rfl <;> rcases dichotomy b with rfl | rfl
  · rfl
  · simp only [sign_one, sign_neg] at hab; norm_num at hab
  · simp only [sign_one, sign_neg] at hab; norm_num at hab
  · rfl

lemma sign_mul (a b : TwoGrp) : sign (a * b) = sign a * sign b := by
  rcases dichotomy a with rfl | rfl <;> rcases dichotomy b with rfl | rfl <;> norm_num [sign_one]

end TwoGrp

/-! ### Section 1: Character separation for compact Hausdorff Boolean groups -/

section BooleanPontryagin

/-- Shrink an open neighborhood of `1` to a symmetric open neighborhood `V` with `V * V ⊆ U`. -/
private lemma exists_symm_open_mul_subset {L : Type u} [CommGroup L] [TopologicalSpace L]
    [IsTopologicalGroup L] {U : Set L} (hU : IsOpen U) (h1 : (1 : L) ∈ U) :
    ∃ V : Set L, IsOpen V ∧ (1 : L) ∈ V ∧ (∀ x ∈ V, x⁻¹ ∈ V) ∧
      ∀ x ∈ V, ∀ y ∈ V, x * y ∈ U := by
  have hmem : ((1 : L), (1 : L)) ∈ (fun p : L × L => p.1 * p.2) ⁻¹' U := by simpa using h1
  obtain ⟨W₁, W₂, hW₁, hW₂, h1₁, h1₂, hsub⟩ :=
    isOpen_prod_iff.mp (hU.preimage continuous_mul) 1 1 hmem
  let W : Set L := W₁ ∩ W₂
  have hW : IsOpen W := hW₁.inter hW₂
  have h1W : (1 : L) ∈ W := ⟨h1₁, h1₂⟩
  refine ⟨W ∩ (·⁻¹) ⁻¹' W, hW.inter (hW.preimage continuous_inv), ⟨h1W, by simpa using h1W⟩,
    fun x hx => ⟨hx.2, by simpa using hx.1⟩, fun x hx y hy => @hsub (x, y) ⟨hx.1.1, hy.1.2⟩⟩

/-- In any compact Hausdorff commutative group `L` of exponent `2`, any non-identity element
remains nontrivial in a second-countable compact Hausdorff commutative quotient of `L`. -/
private lemma exists_secondCountable_quotient {L : Type u} [CommGroup L] [TopologicalSpace L]
    [IsTopologicalGroup L] [CompactSpace L] [T2Space L] (hexp : ∀ x : L, x * x = 1)
    {y₀ : L} (hy₀ : y₀ ≠ 1) :
    ∃ N : Subgroup L, IsClosed (N : Set L) ∧ y₀ ∉ N ∧ SecondCountableTopology (L ⧸ N) := by
  have hU₀_open : IsOpen ({y₀}ᶜ : Set L) := isClosed_singleton.isOpen_compl
  have h1₀ : (1 : L) ∈ ({y₀}ᶜ : Set L) := fun h => hy₀ (mem_singleton_iff.mp h).symm
  have step : ∀ S : {W : Set L // IsOpen W ∧ (1 : L) ∈ W},
      ∃ T : {W : Set L // IsOpen W ∧ (1 : L) ∈ W},
        (∀ x ∈ T.1, x⁻¹ ∈ T.1) ∧ (∀ x ∈ T.1, ∀ y ∈ T.1, x * y ∈ S.1) ∧
        closure T.1 ⊆ S.1 := by
    intro ⟨W, hW, h1W⟩
    obtain ⟨V, hV, h1V, hVsym, hVV⟩ := exists_symm_open_mul_subset hW h1W
    refine ⟨⟨V, hV, h1V⟩, hVsym, hVV, fun x hx => ?_⟩
    have hopen : IsOpen ((x * ·) '' V) := by
      have heq : (x * ·) '' V = (x⁻¹ * ·) ⁻¹' V := by ext z; simp
      rw [heq]
      exact hV.preimage (continuous_const_mul x⁻¹)
    obtain ⟨_, ⟨v, hv, rfl⟩, hxvV⟩ :=
      mem_closure_iff.mp hx ((x * ·) '' V) hopen ⟨1, h1V, mul_one x⟩
    have hxv : x = (x * v) * v⁻¹ := by simp
    rw [hxv]
    exact hVV (x * v) hxvV v⁻¹ (hVsym v hv)
  let seq : ℕ → {W : Set L // IsOpen W ∧ (1 : L) ∈ W} :=
    Nat.rec ⟨{y₀}ᶜ, hU₀_open, h1₀⟩ fun _ S => Classical.choose (step S)
  have hseq : ∀ k : ℕ,
      (∀ x ∈ (seq (k + 1)).1, x⁻¹ ∈ (seq (k + 1)).1) ∧
      (∀ x ∈ (seq (k + 1)).1, ∀ y ∈ (seq (k + 1)).1, x * y ∈ (seq k).1) ∧
      closure (seq (k + 1)).1 ⊆ (seq k).1 :=
    fun k => Classical.choose_spec (step (seq k))
  have hseq_sub : ∀ k : ℕ, (seq (k + 1)).1 ⊆ (seq k).1 := fun k _ hx =>
    (hseq k).2.2 (subset_closure hx)
  let N : Subgroup L :=
    { carrier := ⋂ k : ℕ, (seq k).1
      one_mem' := mem_iInter.mpr fun k => (seq k).2.2
      mul_mem' := fun {a b} ha hb => mem_iInter.mpr fun k =>
        (hseq k).2.1 a (mem_iInter.mp ha (k + 1)) b (mem_iInter.mp hb (k + 1))
      inv_mem' := fun {a} ha => by rwa [inv_eq_of_mul_eq_one_right (hexp a)] }
  have hN_eq : (N : Set L) = ⋂ k : ℕ, closure (seq (k + 1)).1 := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      exact mem_iInter.mpr fun k => subset_closure (mem_iInter.mp hx (k + 1))
    · intro x hx
      exact mem_iInter.mpr fun k => (hseq k).2.2 (mem_iInter.mp hx k)
  have hN_closed : IsClosed (N : Set L) := by
    rw [hN_eq]
    exact isClosed_iInter fun _ => isClosed_closure
  have hy₀N : y₀ ∉ N := fun h => (mem_iInter.mp h 0) (mem_singleton y₀)
  refine ⟨N, hN_closed, hy₀N, ?_⟩
  let q : L →* L ⧸ N := QuotientGroup.mk' N
  have hq_cont : Continuous q := continuous_quot_mk
  have hq_open : IsOpenMap q := QuotientGroup.isOpenMap_coe
  have hcl_anti : Antitone fun k : ℕ => closure (seq (k + 1)).1 :=
    antitone_nat_of_succ_le fun k => closure_mono (hseq_sub (k + 1))
  have hnhds : ∀ W : Set (L ⧸ N), IsOpen W → (1 : L ⧸ N) ∈ W →
      ∃ k : ℕ, q '' (seq (k + 1)).1 ⊆ W := by
    intro W hW h1W
    have hN_sub : (⋂ k : ℕ, closure (seq (k + 1)).1) ⊆ q ⁻¹' W := by
      rw [← hN_eq]
      intro x hx
      have hqx : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      change q x ∈ W
      rwa [hqx]
    let K : ℕ → Set L := fun k => closure (seq (k + 1)).1 ∩ (q ⁻¹' W)ᶜ
    have hK_empty : (⋂ k : ℕ, K k) = ∅ := by
      ext x
      simp only [K, mem_iInter, mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
      intro hall
      exact (hall 0).2 (hN_sub (mem_iInter.mpr fun k => (hall k).1))
    have hK_anti : Antitone K := fun _ _ hij _ hx => ⟨hcl_anti hij hx.1, hx.2⟩
    have hK_open : ∀ k : ℕ, IsOpen (K k)ᶜ := fun _ =>
      (isClosed_closure.inter (hW.preimage hq_cont).isClosed_compl).isOpen_compl
    have hK_cov : univ ⊆ ⋃ k : ℕ, (K k)ᶜ := fun x _ => by
      rw [← compl_iInter, hK_empty, compl_empty]; exact mem_univ x
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun k : ℕ => (K k)ᶜ) hK_open hK_cov
    let k : ℕ := S.sup id
    have hk : K k = ∅ := eq_empty_iff_forall_notMem.mpr fun x hxk => by
      have hxU := hS (mem_univ x)
      simp only [mem_iUnion, mem_compl_iff] at hxU
      obtain ⟨j, hjS, hxj⟩ := hxU
      exact hxj (hK_anti (Finset.le_sup (f := id) hjS) hxk)
    refine ⟨k, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    by_contra hxW
    have hmem : x ∈ K k := ⟨subset_closure hx, hxW⟩
    rw [hk] at hmem
    exact hmem
  let V : ℕ → Set (L ⧸ N) := fun k => q '' (seq (k + 1)).1
  have hV_open : ∀ k, IsOpen (V k) := fun k => hq_open _ (seq (k + 1)).2.1
  have hV_one : ∀ k, (1 : L ⧸ N) ∈ V k := fun k => ⟨1, (seq (k + 1)).2.2, map_one q⟩
  have hV_mul : ∀ k, ∀ a ∈ V (k + 1), ∀ b ∈ V (k + 1), a⁻¹ * b ∈ V k := by
    intro k a ha b hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    exact ⟨x⁻¹ * y, (hseq (k + 1)).2.1 x⁻¹ ((hseq (k + 1)).1 x hx) y hy, by
      simp only [map_mul, map_inv]⟩
  have htr_open : ∀ (k : ℕ) (z : L ⧸ N), IsOpen ((z * ·) '' V k) := fun k z => by
    have heq : (z * ·) '' V k = (z⁻¹ * ·) ⁻¹' V k := by ext w; simp
    rw [heq]
    exact (hV_open k).preimage (continuous_const_mul z⁻¹)
  have hcover : ∀ k : ℕ, ∃ F : Finset (L ⧸ N), (⋃ z ∈ F, (z * ·) '' V k) = univ := fun k => by
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun z : L ⧸ N => (z * ·) '' V k)
      (htr_open k) (fun w _ => mem_iUnion.mpr ⟨w, 1, hV_one k, mul_one w⟩)
    exact ⟨F, univ_subset_iff.mp hF⟩
  choose F hF using hcover
  let B : Set (Set (L ⧸ N)) := ⋃ k : ℕ, ⋃ z ∈ F (k + 1), {(z * ·) '' V (k + 1)}
  have hB_count : B.Countable :=
    countable_iUnion fun k =>
      (F (k + 1)).countable_toSet.biUnion fun _ _ => countable_singleton _
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro U hU
      simp only [B, mem_iUnion, mem_singleton_iff] at hU
      obtain ⟨k, z, _, rfl⟩ := hU
      exact htr_open (k + 1) z
    · intro w W hwW hW
      obtain ⟨k, hk⟩ := hnhds ((w * ·) ⁻¹' W) (hW.preimage (continuous_const_mul w))
        (by simpa using hwW)
      have hmem : w ∈ ⋃ z ∈ F (k + 1), (z * ·) '' V (k + 1) := by
        rw [hF (k + 1)]; exact mem_univ w
      simp only [mem_iUnion] at hmem
      obtain ⟨z, hzF, u, huV, hzu⟩ := hmem
      refine ⟨(z * ·) '' V (k + 1), ?_, ⟨u, huV, hzu⟩, ?_⟩
      · simp only [B, mem_iUnion, mem_singleton_iff]
        exact ⟨k, z, hzF, rfl⟩
      · rintro _ ⟨v, hvV, rfl⟩
        have hwu : w * (u⁻¹ * v) ∈ W := hk (hV_mul k u huV v hvV)
        have hcalc : w * (u⁻¹ * v) = z * v := by
          rw [← hzu, mul_assoc, mul_inv_cancel_left]
        rwa [hcalc] at hwu
  exact hB_basis.secondCountableTopology hB_count

/-- Uniform continuity slice lemma for a continuous function on `Q × Q` (`Q` compact). -/
private lemma exists_nhds_sup_sub_lt {Q : Type u} [TopologicalSpace Q] [CompactSpace Q]
    (Φ : Q × Q → ℝ) (hΦ : Continuous Φ) (x₁ : Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ nhds x₁, ∀ x₂ ∈ U, ∀ y : Q, |Φ (x₂, y) - Φ (x₁, y)| < ε := by
  let W : Set (Q × Q) := {p | |Φ p - Φ (x₁, p.2)| < ε}
  have hW_open : IsOpen W :=
    isOpen_Iio.preimage ((hΦ.sub (hΦ.comp (continuous_const.prodMk continuous_snd))).abs)
  have hsub : ({x₁} : Set Q) ×ˢ (univ : Set Q) ⊆ W := by
    rintro ⟨x, y⟩ ⟨hx, _⟩
    have hxx : x = x₁ := mem_singleton_iff.mp hx
    subst hxx
    change |Φ (x, y) - Φ (x, y)| < ε
    simpa using hε
  obtain ⟨U, V, hU, _, hx₁U, hunivV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hW_open hsub
  exact ⟨U, hU.mem_nhds (hx₁U (mem_singleton x₁)),
    fun x₂ hx₂ y => hUV ⟨hx₂, hunivV (mem_univ y)⟩⟩

/-- Simultaneous diagonalization lemma: if a commutative group `L` acts by linear involutions on a
finite-dimensional real vector space `S` and `y₀ : L` does not act trivially, then `S` contains a
nonzero common eigenvector with `y₀`-eigenvalue `-1`, giving `χ : L →* TwoGrp` with `χ y₀ ≠ 1`. -/
private lemma exists_common_eigenvector_of_comm_involution {L : Type u} [CommGroup L]
    {S : Type u} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    (ρ : L → S →ₗ[ℝ] S)
    (hρ_mul : ∀ z₁ z₂ : L, ρ (z₁ * z₂) = ρ z₁ ∘ₗ ρ z₂)
    (hρ_inv : ∀ z : L, ∀ v : S, ρ z (ρ z v) = v)
    {y₀ : L} {v₀ : S} (hv₀ : ρ y₀ v₀ ≠ v₀) :
    ∃ (u : S) (χ : L →* TwoGrp), u ≠ 0 ∧ χ y₀ ≠ 1 ∧
      ∀ z : L, ρ z u = TwoGrp.sign (χ z) • u := by
  have hρ_comm : ∀ z₁ z₂ : L, ∀ v : S, ρ z₁ (ρ z₂ v) = ρ z₂ (ρ z₁ v) := fun z₁ z₂ v => by
    change (ρ z₁ ∘ₗ ρ z₂) v = (ρ z₂ ∘ₗ ρ z₁) v
    rw [← hρ_mul, ← hρ_mul, mul_comm]
  let P : Submodule ℝ S → Prop := fun W =>
    W ≠ ⊥ ∧ (∀ w ∈ W, ρ y₀ w = -w) ∧ ∀ z : L, ∀ w ∈ W, ρ z w ∈ W
  let W₀ : Submodule ℝ S := LinearMap.ker (ρ y₀ + LinearMap.id)
  have hPW₀ : P W₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro hbot
      have hmem : v₀ - ρ y₀ v₀ ∈ W₀ := by
        change ρ y₀ (v₀ - ρ y₀ v₀) + (v₀ - ρ y₀ v₀) = 0
        rw [map_sub, hρ_inv]
        abel
      rw [hbot, Submodule.mem_bot, sub_eq_zero] at hmem
      exact hv₀ hmem.symm
    · intro w hw
      change ρ y₀ w + w = 0 at hw
      exact eq_neg_of_add_eq_zero_left hw
    · intro z w hw
      change ρ y₀ w + w = 0 at hw
      change ρ y₀ (ρ z w) + ρ z w = 0
      rw [hρ_comm, ← map_add, hw, map_zero]
  let hasDim : ℕ → Prop := fun d => ∃ W : Submodule ℝ S, P W ∧ Module.finrank ℝ W = d
  have hex : ∃ d : ℕ, hasDim d := ⟨Module.finrank ℝ W₀, W₀, hPW₀, rfl⟩
  classical
  obtain ⟨W, ⟨hW_ne, hW_y₀, hW_inv⟩, hW_dim⟩ := Nat.find_spec hex
  have hW_min : ∀ W' : Submodule ℝ S, P W' → Nat.find hex ≤ Module.finrank ℝ W' :=
    fun W' hW' => Nat.find_min' hex ⟨W', hW', rfl⟩
  have hscalar : ∀ z : L, (∀ w ∈ W, ρ z w = w) ∨ (∀ w ∈ W, ρ z w = -w) := by
    intro z
    by_contra hnot
    have h1 : ∃ w ∈ W, ρ z w ≠ w := by
      by_contra hall
      exact hnot (Or.inl fun w hw => by_contra fun hne => hall ⟨w, hw, hne⟩)
    have h2 : ∃ w ∈ W, ρ z w ≠ -w := by
      by_contra hall
      exact hnot (Or.inr fun w hw => by_contra fun hne => hall ⟨w, hw, hne⟩)
    obtain ⟨w₁, hw₁, hw₁_ne⟩ := h1
    obtain ⟨w₂, hw₂, hw₂_ne⟩ := h2
    let W' : Submodule ℝ S := W ⊓ LinearMap.ker (ρ z + LinearMap.id)
    have hPW' : P W' := by
      refine ⟨?_, fun w hw => hW_y₀ w hw.1, fun g w hw => ⟨hW_inv g w hw.1, ?_⟩⟩
      · intro hbot
        have hm : w₁ - ρ z w₁ ∈ W' := by
          refine ⟨W.sub_mem hw₁ (hW_inv z w₁ hw₁), ?_⟩
          change ρ z (w₁ - ρ z w₁) + (w₁ - ρ z w₁) = 0
          rw [map_sub, hρ_inv]
          abel
        rw [hbot, Submodule.mem_bot, sub_eq_zero] at hm
        exact hw₁_ne hm.symm
      · have hz : ρ z w + w = 0 := hw.2
        change ρ z (ρ g w) + ρ g w = 0
        rw [hρ_comm, ← map_add, hz, map_zero]
    have hlt : W' < W := by
      refine lt_of_le_of_ne inf_le_left fun heq => ?_
      have hplus_W : w₂ + ρ z w₂ ∈ W := W.add_mem hw₂ (hW_inv z w₂ hw₂)
      rw [← heq] at hplus_W
      have hz : ρ z (w₂ + ρ z w₂) + (w₂ + ρ z w₂) = 0 := hplus_W.2
      rw [map_add, hρ_inv] at hz
      have h2s : (2 : ℝ) • (w₂ + ρ z w₂) = 0 := by
        rw [two_smul]
        convert hz using 1
        abel
      have hzero : w₂ + ρ z w₂ = 0 := (smul_eq_zero.mp h2s).resolve_left two_ne_zero
      exact hw₂_ne (eq_neg_of_add_eq_zero_right hzero)
    have hdim_lt : Module.finrank ℝ W' < Nat.find hex := by
      rw [← hW_dim]
      exact Submodule.finrank_lt_finrank_of_lt hlt
    exact not_lt_of_ge (hW_min W' hPW') hdim_lt
  obtain ⟨u, huW, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  have hneg_ne : -u ≠ u := by
    intro heq
    have h2u : (2 : ℝ) • u = 0 := by
      calc (2 : ℝ) • u = u + u := two_smul ℝ u
        _ = u + (-u) := by nth_rewrite 2 [← heq]; rfl
        _ = 0 := add_neg_cancel u
    exact hu_ne ((smul_eq_zero.mp h2u).resolve_left two_ne_zero)
  let χFun : L → TwoGrp := fun z => if ρ z u = u then 1 else TwoGrp.neg
  have hχ_act : ∀ z : L, ρ z u = TwoGrp.sign (χFun z) • u := by
    intro z
    rcases hscalar z with hpos | hneg
    · have hz : ρ z u = u := hpos u huW
      simp only [χFun, if_pos hz, TwoGrp.sign_one, one_smul]
      exact hz
    · have hz : ρ z u = -u := hneg u huW
      have hne : ρ z u ≠ u := hz.symm ▸ hneg_ne
      simp only [χFun, if_neg hne, TwoGrp.sign_neg, neg_smul, one_smul]
      exact hz
  have hsmul_inj : ∀ a b : ℝ, a • u = b • u → a = b := fun a b hab => by
    have h0 : (a - b) • u = 0 := by rw [sub_smul, hab, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hu_ne)
  let χ : L →* TwoGrp :=
    { toFun := χFun
      map_one' := TwoGrp.sign_injective <| hsmul_inj _ _ <| by
        have h1 : ρ 1 u = u := by
          have := congr_arg (fun f => f (ρ 1 u)) (hρ_mul 1 1)
          simp only [mul_one, LinearMap.comp_apply, hρ_inv] at this
          exact this.symm
        rw [← hχ_act 1, h1, TwoGrp.sign_one, one_smul]
      map_mul' := fun z₁ z₂ => TwoGrp.sign_injective <| hsmul_inj _ _ <| by
        rw [← hχ_act (z₁ * z₂), hρ_mul, LinearMap.comp_apply, hχ_act z₂, map_smul,
          hχ_act z₁, smul_smul, TwoGrp.sign_mul, mul_comm] }
  have hχ_y₀ : χ y₀ ≠ 1 := by
    intro h1
    have hact : ρ y₀ u = TwoGrp.sign (χ y₀) • u := hχ_act y₀
    rw [h1, TwoGrp.sign_one, one_smul, hW_y₀ u huW] at hact
    exact hneg_ne hact
  exact ⟨u, χ, hu_ne, hχ_y₀, hχ_act⟩

/-- Construct the compact self-adjoint Haar convolution operator `f ↦ (x ↦ ∫ φ(x * y) f(y) dμ)`
associated to a continuous kernel `φ : C(Q, ℝ)` with `|φ| ≤ 1` on a second-countable compact
commutative group `Q` with Borel probability measure `μ`. -/
private lemma exists_compact_symm_haarConv {Q : Type u} [CommGroup Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [CompactSpace Q] [SecondCountableTopology Q] [MeasurableSpace Q]
    [BorelSpace Q] {μ : Measure Q} [IsProbabilityMeasure μ]
    (φ : C(Q, ℝ)) (hφ_abs : ∀ x : Q, |φ x| ≤ 1) :
    ∃ K : Lp ℝ 2 μ →L[ℝ] (Q →ᵇ ℝ),
      (∀ (f : Lp ℝ 2 μ) (x : Q), K f x = ∫ y : Q, φ (x * y) * f y ∂μ) ∧
      IsCompactOperator K ∧
      (((BoundedContinuousFunction.toLp 2 μ ℝ).comp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
        Module.End ℝ (Lp ℝ 2 μ)).IsSymmetric := by
  have hμ_univ : μ univ = 1 := measure_univ
  -- Step 2: Kernel slices `kBCF x : Q →ᵇ ℝ`, `y ↦ φ (x * y)`, and embedding `iota` into `L²(μ)`.
  let iota : (Q →ᵇ ℝ) →L[ℝ] Lp ℝ 2 μ := BoundedContinuousFunction.toLp 2 μ ℝ
  have hiota_op : ‖iota‖ ≤ 1 := by
    have h := BoundedContinuousFunction.toLp_norm_le (E := ℝ) (p := 2) (𝕜 := ℝ) μ
    simpa [iota, MeasureTheory.measureUnivNNReal, hμ_univ] using h
  have hiota_norm : ∀ g : Q →ᵇ ℝ, ‖iota g‖ ≤ ‖g‖ := fun g =>
    (iota.le_opNorm g).trans ((mul_le_mul_of_nonneg_right hiota_op (norm_nonneg g)).trans_eq
      (one_mul _))
  let kBCF : Q → (Q →ᵇ ℝ) := fun x =>
    BoundedContinuousFunction.mkOfCompact
      (ContinuousMap.mk (fun y => φ (x * y)) (φ.continuous.comp (continuous_const_mul x)))
  have hk_apply : ∀ x y : Q, kBCF x y = φ (x * y) := fun _ _ => rfl
  have hk_norm : ∀ x : Q, ‖kBCF x‖ ≤ 1 := fun x =>
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun y => by
      simpa [hk_apply, Real.norm_eq_abs] using hφ_abs (x * y)
  have hk_cont : ∀ (x₁ : Q) {ε : ℝ}, 0 < ε →
      ∃ U ∈ nhds x₁, ∀ x₂ ∈ U, ‖kBCF x₂ - kBCF x₁‖ ≤ ε := by
    intro x₁ ε hε
    obtain ⟨U, hU, hbound⟩ := exists_nhds_sup_sub_lt (fun p : Q × Q => φ (p.1 * p.2))
      (φ.continuous.comp continuous_mul) x₁ hε
    refine ⟨U, hU, fun x₂ hx₂ => (BoundedContinuousFunction.norm_le hε.le).mpr fun y => ?_⟩
    simpa [hk_apply, Real.norm_eq_abs] using (hbound x₂ hx₂ y).le
  -- Step 3: Compact convolution operator `K : L²(μ) →L[ℝ] (Q →ᵇ ℝ)` and `T = iota ∘L K`.
  have hKFun_cont : ∀ f : Lp ℝ 2 μ, Continuous fun x : Q => inner ℝ (iota (kBCF x)) f := by
    intro f
    refine continuous_iff_continuousAt.mpr fun x₁ => ?_
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / (‖f‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨U, hU, hUb⟩ := hk_cont x₁ hδ
    filter_upwards [hU] with x₂ hx₂
    have hdiff : |inner ℝ (iota (kBCF x₂)) f - inner ℝ (iota (kBCF x₁)) f| ≤ δ * ‖f‖ := by
      rw [← inner_sub_left, ← map_sub]
      calc |inner ℝ (iota (kBCF x₂ - kBCF x₁)) f|
          ≤ ‖iota (kBCF x₂ - kBCF x₁)‖ * ‖f‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖kBCF x₂ - kBCF x₁‖ * ‖f‖ :=
            mul_le_mul_of_nonneg_right (hiota_norm _) (norm_nonneg f)
        _ ≤ δ * ‖f‖ := mul_le_mul_of_nonneg_right (hUb x₂ hx₂) (norm_nonneg f)
    have hlt : δ * ‖f‖ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg f]
    simpa [Real.dist_eq] using lt_of_le_of_lt hdiff hlt
  let KLin : Lp ℝ 2 μ →ₗ[ℝ] (Q →ᵇ ℝ) :=
    { toFun := fun f => BoundedContinuousFunction.mkOfCompact
        (ContinuousMap.mk (fun x => inner ℝ (iota (kBCF x)) f) (hKFun_cont f))
      map_add' := fun f g => by ext x; exact inner_add_right _ f g
      map_smul' := fun r f => by ext x; exact inner_smul_right _ f r }
  let K : Lp ℝ 2 μ →L[ℝ] (Q →ᵇ ℝ) := KLin.mkContinuous 1 fun f =>
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => by
      calc ‖KLin f x‖ = |inner ℝ (iota (kBCF x)) f| := Real.norm_eq_abs _
        _ ≤ ‖iota (kBCF x)‖ * ‖f‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖kBCF x‖ * ‖f‖ := mul_le_mul_of_nonneg_right (hiota_norm _) (norm_nonneg f)
        _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (hk_norm x) (norm_nonneg f)
  have hK_apply : ∀ (f : Lp ℝ 2 μ) (x : Q), K f x = ∫ y : Q, φ (x * y) * f y ∂μ := by
    intro f x
    change inner ℝ (iota (kBCF x)) f = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [BoundedContinuousFunction.coeFn_toLp (μ := μ) (p := 2) (𝕜 := ℝ)
      (kBCF x)] with y hy
    change inner ℝ ((iota (kBCF x)) y) (f y) = φ (x * y) * f y
    rw [hy, hk_apply]
    simp [mul_comm]
  have hK_compact : IsCompactOperator K := by
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall
      (K : Lp ℝ 2 μ →ₗ[ℝ] (Q →ᵇ ℝ)) zero_lt_one).mpr
      (BoundedContinuousFunction.arzela_ascoli (Icc (-1 : ℝ) 1) isCompact_Icc _ ?_ ?_)
    · rintro _ x ⟨f, hf, rfl⟩
      have hfn : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hf
      have hKop : ‖K‖ ≤ 1 := LinearMap.mkContinuous_norm_le KLin zero_le_one _
      have habs : |K f x| ≤ 1 := by
        calc |K f x| ≤ ‖K f‖ := by
              simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (K f) x
          _ ≤ ‖K‖ * ‖f‖ := K.le_opNorm f
          _ ≤ 1 * 1 := mul_le_mul hKop hfn (norm_nonneg f) zero_le_one
          _ = 1 := one_mul 1
      exact abs_le.mp habs
    · intro x₁
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      obtain ⟨U, hU, hUb⟩ := hk_cont x₁ (half_pos hε)
      filter_upwards [hU] with x₂ hx₂ ⟨_, f, hf, rfl⟩
      have hfn : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hf
      have hdiff : |K f x₂ - K f x₁| ≤ ε / 2 := by
        change |inner ℝ (iota (kBCF x₂)) f - inner ℝ (iota (kBCF x₁)) f| ≤ ε / 2
        rw [← inner_sub_left, ← map_sub]
        calc |inner ℝ (iota (kBCF x₂ - kBCF x₁)) f|
            ≤ ‖iota (kBCF x₂ - kBCF x₁)‖ * ‖f‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖kBCF x₂ - kBCF x₁‖ * ‖f‖ :=
              mul_le_mul_of_nonneg_right (hiota_norm _) (norm_nonneg f)
          _ ≤ (ε / 2) * 1 := mul_le_mul (hUb x₂ hx₂) hfn (norm_nonneg f) (half_pos hε).le
          _ = ε / 2 := mul_one _
      rw [dist_comm, Real.dist_eq]
      exact lt_of_le_of_lt hdiff (half_lt_self hε)
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := iota.comp K
  have hL1 : ∀ f : Lp ℝ 2 μ, Integrable f μ := fun f => (Lp.memLp f).integrable one_le_two
  have hT_symm : (T : Module.End ℝ (Lp ℝ 2 μ)).IsSymmetric := by
    intro f g
    change inner ℝ (iota (K f)) g = inner ℝ f (iota (K g))
    rw [L2.inner_def, L2.inner_def]
    have h1 : ∫ x : Q, inner ℝ ((iota (K f)) x) (g x) ∂μ =
        ∫ x : Q, (∫ y : Q, φ (x * y) * f y * g x ∂μ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [BoundedContinuousFunction.coeFn_toLp (μ := μ) (p := 2) (𝕜 := ℝ) (K f)]
        with x hx
      change g x * (iota (K f)) x = _
      rw [hx, hK_apply, mul_comm (g x), ← integral_mul_const]
    have h2 : ∫ y : Q, inner ℝ (f y) ((iota (K g)) y) ∂μ =
        ∫ y : Q, (∫ x : Q, φ (x * y) * f y * g x ∂μ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [BoundedContinuousFunction.coeFn_toLp (μ := μ) (p := 2) (𝕜 := ℝ) (K g)]
        with y hy
      change (iota (K g)) y * f y = _
      rw [hy, hK_apply, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all μ fun x => ?_)
      change φ (y * x) * g x * f y = φ (x * y) * f y * g x
      rw [mul_comm y x, mul_right_comm]
    rw [h1, h2]
    have hprod_int : Integrable (fun p : Q × Q => f p.2 * g p.1) (μ.prod μ) := by
      have hgp : Integrable (fun p : Q × Q => g p.1 * f p.2) (μ.prod μ) :=
        (hL1 g).mul_prod (hL1 f)
      exact hgp.congr (ae_of_all _ fun p => by
        change g p.1 * f p.2 = f p.2 * g p.1
        exact mul_comm (g p.1) (f p.2))
    have hker_int : Integrable (fun p : Q × Q => φ (p.1 * p.2) * f p.2 * g p.1) (μ.prod μ) := by
      have hmeas : AEStronglyMeasurable (fun p : Q × Q => φ (p.1 * p.2) * f p.2 * g p.1)
          (μ.prod μ) :=
        ((φ.continuous.comp continuous_mul).aestronglyMeasurable.mul
          ((hL1 f).aestronglyMeasurable.comp_snd)).mul ((hL1 g).aestronglyMeasurable.comp_fst)
      refine hprod_int.norm.mono' hmeas (ae_of_all _ fun p => ?_)
      change |φ (p.1 * p.2) * f p.2 * g p.1| ≤ |f p.2 * g p.1|
      rw [abs_mul, abs_mul, abs_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hφ_abs _) (by positivity)).trans_eq (one_mul _)
    exact integral_integral_swap hker_int
  exact ⟨K, hK_apply, hK_compact, hT_symm⟩

private lemma ae_eq_comp_mul {Q : Type u} [CommGroup Q] [MeasurableSpace Q] {μ : Measure Q}
    (z : Q) (hmp : MeasurePreserving (z * ·) μ μ) {a b : Q → ℝ} (hab : a =ᵐ[μ] b) :
    (fun x => a (z * x)) =ᵐ[μ] fun x => b (z * x) :=
  hmp.quasiMeasurePreserving.tendsto_ae.eventually hab

/-- Point separation by continuous `TwoGrp`-characters on a second-countable compact Hausdorff
commutative group `Q` of exponent `2`, via spectral decomposition of Haar convolution. -/
private lemma exists_continuous_char_ne_one_secondCountable {Q : Type u} [CommGroup Q]
    [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q]
    (μ : Measure Q) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (hexp : ∀ x : Q, x * x = 1) {y₀ : Q} (hy₀ : y₀ ≠ 1) :
    ∃ χ : Q →* TwoGrp, Continuous χ ∧ χ y₀ ≠ 1 := by
  obtain ⟨V, hV_open, h1V, _, hVV⟩ :=
    exists_symm_open_mul_subset (L := Q) isClosed_singleton.isOpen_compl
      (show (1 : Q) ∈ ({y₀}ᶜ : Set Q) from fun h => hy₀ (mem_singleton_iff.mp h).symm)
  obtain ⟨φ, hφ_zero, hφ_one, hφ_range⟩ :=
    exists_continuous_zero_one_of_isClosed hV_open.isClosed_compl
      (isClosed_singleton (x := (1 : Q))) (disjoint_singleton_right.mpr fun h => h h1V)
  have hφ_abs : ∀ x : Q, |φ x| ≤ 1 := fun x =>
    abs_le.mpr ⟨by linarith [(hφ_range x).1], (hφ_range x).2⟩
  have hφ1 : φ 1 = 1 := hφ_one (mem_singleton 1)
  have hφ_supp : ∀ x : Q, φ x ≠ 0 → x ∈ V := fun x hx =>
    by_contra fun hxV => hx (hφ_zero hxV)
  let iota : (Q →ᵇ ℝ) →L[ℝ] Lp ℝ 2 μ := BoundedContinuousFunction.toLp 2 μ ℝ
  obtain ⟨K, hK_apply, hK_compact, hT_symm⟩ := exists_compact_symm_haarConv (μ := μ) φ hφ_abs
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := iota.comp K
  have hT_compact : IsCompactOperator T := hK_compact.clm_comp iota
  -- Equivariance of `T` under the commuting translation involutions `tr z`.
  have hmp : ∀ z : Q, MeasurePreserving (z * ·) μ μ := fun z =>
    ⟨(continuous_const_mul z).measurable, map_mul_left_eq_self μ z⟩
  let tr : Q → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ := fun z =>
    Lp.compMeasurePreservingₗ ℝ (z * ·) (hmp z)
  have htr_ae : ∀ (z : Q) (f : Lp ℝ 2 μ), tr z f =ᵐ[μ] fun x => f (z * x) := fun z f =>
    Lp.coeFn_compMeasurePreserving f (hmp z)
  have htr_mul : ∀ z₁ z₂ : Q, ∀ f : Lp ℝ 2 μ, tr (z₁ * z₂) f = tr z₁ (tr z₂ f) := by
    intro z₁ z₂ f
    apply Lp.ext_iff.mpr
    have h1 := htr_ae (z₁ * z₂) f
    have h2 := htr_ae z₁ (tr z₂ f)
    have h3 : (fun x => (tr z₂ f) (z₁ * x)) =ᵐ[μ] fun x => f (z₂ * (z₁ * x)) :=
      ae_eq_comp_mul z₁ (hmp z₁) (htr_ae z₂ f)
    refine h1.trans ((h2.trans h3).trans (ae_of_all μ fun x => ?_)).symm
    change f (z₂ * (z₁ * x)) = f (z₁ * z₂ * x)
    rw [← mul_assoc, mul_comm z₂ z₁]
  have htr_inv : ∀ (z : Q) (f : Lp ℝ 2 μ), tr z (tr z f) = f := fun z f => by
    rw [← htr_mul, hexp]
    refine Lp.ext_iff.mpr ((htr_ae 1 f).trans (ae_of_all μ fun x => ?_))
    change f (1 * x) = f x
    rw [one_mul]
  have htr_symm : ∀ (z : Q) (f g : Lp ℝ 2 μ), inner ℝ (tr z f) g = inner ℝ f (tr z g) :=
    fun z f g => by
      rw [L2.inner_def, L2.inner_def]
      have h1 : ∫ x : Q, inner ℝ ((tr z f) x) (g x) ∂μ = ∫ x : Q, f (z * x) * g x ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [htr_ae z f] with x hx
        simp [hx, mul_comm]
      have h2 : ∫ x : Q, inner ℝ (f x) ((tr z g) x) ∂μ = ∫ x : Q, f x * g (z * x) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [htr_ae z g] with x hx
        simp [hx, mul_comm]
      rw [h1, h2, ← integral_mul_left_eq_self (fun x => f x * g (z * x)) z]
      refine integral_congr_ae (ae_of_all μ fun x => ?_)
      change f (z * x) * g x = f (z * x) * g (z * (z * x))
      rw [← mul_assoc z z x, hexp z, one_mul]
  have hK_tr : ∀ (z : Q) (f : Lp ℝ 2 μ) (x : Q), K (tr z f) x = K f (z * x) := fun z f x => by
    rw [hK_apply, hK_apply]
    have h1 : ∫ y : Q, φ (x * y) * (tr z f) y ∂μ = ∫ y : Q, φ (x * y) * f (z * y) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [htr_ae z f] with y hy
      rw [hy]
    rw [h1, ← integral_mul_left_eq_self (fun y => φ (x * y) * f (z * y)) z]
    refine integral_congr_ae (ae_of_all μ fun y => ?_)
    change φ (x * (z * y)) * f (z * (z * y)) = φ (z * x * y) * f y
    rw [← mul_assoc x z y, mul_comm x z, ← mul_assoc z z y, hexp z, one_mul]
  have hT_tr : ∀ (z : Q) (f : Lp ℝ 2 μ), T (tr z f) = tr z (T f) := fun z f => by
    apply Lp.ext_iff.mpr
    have h1 := BoundedContinuousFunction.coeFn_toLp (μ := μ) (p := 2) (𝕜 := ℝ) (K (tr z f))
    have h2 := htr_ae z (iota (K f))
    have h3 : (fun x => (iota (K f)) (z * x)) =ᵐ[μ] fun x => K f (z * x) :=
      ae_eq_comp_mul z (hmp z)
        (BoundedContinuousFunction.coeFn_toLp (μ := μ) (p := 2) (𝕜 := ℝ) (K f))
    exact (h1.trans (ae_of_all μ fun x => hK_tr z f x)).trans (h2.trans h3).symm
  -- Step 5: `T (tr y₀ φL2 - φL2) ≠ 0`, yielding a nonzero eigenspace moved by `tr y₀`.
  let φBCF : Q →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact φ
  let φL2 : Lp ℝ 2 μ := iota φBCF
  let w : Lp ℝ 2 μ := tr y₀ φL2 - φL2
  have hTw_ne : T w ≠ 0 := by
    intro hTw
    have hae : (K w : Q → ℝ) =ᵐ[μ] (0 : Q → ℝ) := by
      have h1 := BoundedContinuousFunction.coeFn_toLp (μ := μ) (p := 2) (𝕜 := ℝ) (K w)
      have h2 : (T w : Q → ℝ) =ᵐ[μ] (0 : Q → ℝ) := by rw [hTw]; exact Lp.coeFn_zero ℝ 2 μ
      exact h1.symm.trans h2
    have hKw1 : K w 1 = 0 :=
      congr_fun (((K w).continuous.ae_eq_iff_eq μ continuous_const).mp hae) 1
    have hsub : K w 1 = K φL2 y₀ - K φL2 1 := by
      simp only [w, map_sub, BoundedContinuousFunction.sub_apply, hK_tr, mul_one]
    have hKφ_y₀ : K φL2 y₀ = 0 := by
      rw [hK_apply]
      have h0 : (fun y : Q => φ (y₀ * y) * φL2 y) =ᵐ[μ] (0 : Q → ℝ) := by
        filter_upwards [BoundedContinuousFunction.coeFn_toLp (μ := μ) (p := 2) (𝕜 := ℝ) φBCF]
          with y hy
        change φ (y₀ * y) * φL2 y = 0
        rw [hy]
        change φ (y₀ * y) * φ y = 0
        by_cases h1y : φ y = 0
        · simp [h1y]
        · by_cases h2y : φ (y₀ * y) = 0
          · simp [h2y]
          · exfalso
            have hprod : (y₀ * y) * y ∈ ({y₀}ᶜ : Set Q) :=
              hVV (y₀ * y) (hφ_supp _ h2y) y (hφ_supp _ h1y)
            rw [mul_assoc, hexp, mul_one] at hprod
            exact hprod (mem_singleton y₀)
      rw [integral_congr_ae h0]
      exact integral_zero Q ℝ
    have hKφ_1 : 0 < K φL2 1 := by
      rw [hK_apply]
      have heq : (fun y : Q => φ (1 * y) * φL2 y) =ᵐ[μ] fun y : Q => φ y * φ y := by
        filter_upwards [BoundedContinuousFunction.coeFn_toLp (μ := μ) (p := 2) (𝕜 := ℝ) φBCF]
          with y hy
        rw [one_mul, hy]; rfl
      rw [integral_congr_ae heq]
      have hcont_sq : Continuous fun y : Q => φ y * φ y := φ.continuous.mul φ.continuous
      rw [integral_pos_iff_support_of_nonneg (fun y => mul_self_nonneg (φ y))
        (hcont_sq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      exact (isOpen_ne.preimage hcont_sq).measure_pos μ
        ⟨1, by simp [hφ1]⟩
    linarith
  have hex_eig : ∃ c : ℝ, c ≠ 0 ∧
      ∃ v ∈ Module.End.eigenspace (T : Module.End ℝ (Lp ℝ 2 μ)) c, tr y₀ v ≠ v := by
    by_contra hno
    have hfix_all : ∀ (c : ℝ), c ≠ 0 →
        ∀ v ∈ Module.End.eigenspace (T : Module.End ℝ (Lp ℝ 2 μ)) c, tr y₀ v = v :=
      fun c hc v hv => by_contra fun hne => hno ⟨c, hc, v, hv, hne⟩
    have hmem_orth : T w ∈
        (⨆ c : ℝ, Module.End.eigenspace (T : Module.End ℝ (Lp ℝ 2 μ)) c)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.iSup_induction
        (fun c => Module.End.eigenspace (T : Module.End ℝ (Lp ℝ 2 μ)) c)
        (motive := fun u => inner ℝ u (T w) = 0) hu ?_ (inner_zero_left _)
        (fun a b ha hb => by rw [inner_add_left, ha, hb, add_zero])
      intro c v hv
      have hTv : T v = c • v := Module.End.mem_eigenspace_iff.mp hv
      have hsym : inner ℝ v (T w) = inner ℝ (T v) w := (hT_symm v w).symm
      rw [hsym, hTv, inner_smul_left]
      by_cases hc : c = 0
      · simp [hc]
      · have hw0 : inner ℝ v w = 0 := by
          simp only [w, inner_sub_right]
          rw [← htr_symm, hfix_all c hc v hv, sub_self]
        simp [hw0]
    rw [T.orthogonalComplement_iSup_eigenspaces_eq_bot hT_compact hT_symm,
      Submodule.mem_bot] at hmem_orth
    exact hTw_ne hmem_orth
  obtain ⟨c, hc_ne, v₀, hv₀_mem, hv₀_ne⟩ := hex_eig
  let S : Submodule ℝ (Lp ℝ 2 μ) := Module.End.eigenspace (T : Module.End ℝ (Lp ℝ 2 μ)) c
  have : FiniteDimensional ℝ S := T.finite_dimensional_eigenspace hT_compact c hc_ne
  have hS_inv : ∀ (z : Q) {v : Lp ℝ 2 μ}, v ∈ S → tr z v ∈ S := fun z {v} hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change T (tr z v) = c • tr z v
    rw [hT_tr, ← map_smul]
    exact congr_arg (tr z) hv
  let ρ : Q → S →ₗ[ℝ] S := fun z =>
    { toFun := fun v => ⟨tr z v.1, hS_inv z v.2⟩
      map_add' := fun a b => Subtype.ext (map_add (tr z) a.1 b.1)
      map_smul' := fun r a => Subtype.ext (map_smul (tr z) r a.1) }
  have hρ_mul : ∀ z₁ z₂ : Q, ρ (z₁ * z₂) = ρ z₁ ∘ₗ ρ z₂ := fun z₁ z₂ =>
    LinearMap.ext fun v => Subtype.ext (htr_mul z₁ z₂ v.1)
  have hρ_inv : ∀ (z : Q) (v : S), ρ z (ρ z v) = v := fun z v => Subtype.ext (htr_inv z v.1)
  have hv₀S : ρ y₀ ⟨v₀, hv₀_mem⟩ ≠ ⟨v₀, hv₀_mem⟩ := fun h => hv₀_ne (congr_arg Subtype.val h)
  obtain ⟨u, χ, hu_ne, hχ_y₀, hχ_act⟩ :=
    exists_common_eigenvector_of_comm_involution ρ hρ_mul hρ_inv hv₀S
  -- Step 6: Continuity of `χ` via the continuous eigenfunction representative `g = c⁻¹ • K u.1`.
  refine ⟨χ, ?_, hχ_y₀⟩
  have hu1_ne : u.1 ≠ 0 := fun h => hu_ne (Subtype.ext h)
  have hTu : T u.1 = c • u.1 := Module.End.mem_eigenspace_iff.mp u.2
  let g : Q →ᵇ ℝ := c⁻¹ • K u.1
  have hu_eq : u.1 = iota g := by
    simp only [g, map_smul]
    change u.1 = c⁻¹ • T u.1
    rw [hTu, inv_smul_smul₀ hc_ne]
  have hinner_pos : 0 < inner ℝ u.1 u.1 := real_inner_self_pos.mpr hu1_ne
  have hsign_eq : ∀ z : Q, TwoGrp.sign (χ z) = inner ℝ (tr z u.1) u.1 / inner ℝ u.1 u.1 :=
    fun z => by
      have hact : tr z u.1 = TwoGrp.sign (χ z) • u.1 := congr_arg Subtype.val (hχ_act z)
      rw [hact, inner_smul_left]
      simp only [conj_trivial]
      exact (mul_div_cancel_right₀ _ (ne_of_gt hinner_pos)).symm
  have hcorr_eq : ∀ z : Q, inner ℝ (tr z u.1) u.1 = ∫ x : Q, g (z * x) * g x ∂μ := fun z => by
    rw [L2.inner_def]
    have hu_ae : (u.1 : Q → ℝ) =ᵐ[μ] (g : Q → ℝ) := by
      rw [hu_eq]; exact BoundedContinuousFunction.coeFn_toLp (μ := μ) (p := 2) (𝕜 := ℝ) g
    have htr_u : (tr z u.1 : Q → ℝ) =ᵐ[μ] fun x => g (z * x) :=
      (htr_ae z u.1).trans (ae_eq_comp_mul z (hmp z) hu_ae)
    refine integral_congr_ae ?_
    filter_upwards [htr_u, hu_ae] with x hx₁ hx₂
    simp [hx₁, hx₂, mul_comm]
  have hcorr_cont : Continuous fun z : Q => inner ℝ (tr z u.1) u.1 := by
    refine continuous_iff_continuousAt.mpr fun z₁ => ?_
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / (‖g‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨U, hU, hUb⟩ := exists_nhds_sup_sub_lt (fun p : Q × Q => g (p.1 * p.2))
      (g.continuous.comp continuous_mul) z₁ hδ
    filter_upwards [hU] with z₂ hz₂
    rw [Real.dist_eq, hcorr_eq z₂, hcorr_eq z₁]
    have hint1 : Integrable (fun x : Q => g (z₂ * x) * g x) μ :=
      ((g.continuous.comp (continuous_const_mul _)).mul g.continuous)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x : Q => g (z₁ * x) * g x) μ :=
      ((g.continuous.comp (continuous_const_mul _)).mul g.continuous)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hint1 hint2]
    have hpt : ∀ x : Q, ‖g (z₂ * x) * g x - g (z₁ * x) * g x‖ ≤ δ * ‖g‖ := fun x => by
      rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hUb z₂ hz₂ x).le
        (by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm g x)
        (abs_nonneg _) hδ.le
    have hint_le : ‖∫ x : Q, (g (z₂ * x) * g x - g (z₁ * x) * g x) ∂μ‖ ≤ δ * ‖g‖ := by
      calc ‖∫ x : Q, (g (z₂ * x) * g x - g (z₁ * x) * g x) ∂μ‖
          ≤ ∫ x : Q, ‖g (z₂ * x) * g x - g (z₁ * x) * g x‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Q, δ * ‖g‖ ∂μ :=
            integral_mono (hint1.sub hint2).norm (integrable_const _) hpt
        _ = δ * ‖g‖ := by simp
    have hlt : δ * ‖g‖ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg g]
    rw [← Real.norm_eq_abs]
    exact lt_of_le_of_lt hint_le hlt
  have hsign_cont : Continuous fun z : Q => TwoGrp.sign (χ z) := by
    have heq : (fun z : Q => TwoGrp.sign (χ z)) =
        fun z : Q => inner ℝ (tr z u.1) u.1 / inner ℝ u.1 u.1 := funext hsign_eq
    rw [heq]
    exact hcorr_cont.div_const _
  rw [continuous_def]
  intro A _
  have hopen_one : IsOpen (χ ⁻¹' ({1} : Set TwoGrp)) := by
    have heq : χ ⁻¹' ({1} : Set TwoGrp) = (fun z : Q => TwoGrp.sign (χ z)) ⁻¹' Ioi (0 : ℝ) := by
      ext z
      rcases TwoGrp.dichotomy (χ z) with hz | hz <;>
        simp [hz, TwoGrp.neg_ne_one]
    rw [heq]
    exact isOpen_Ioi.preimage hsign_cont
  have hopen_neg : IsOpen (χ ⁻¹' ({TwoGrp.neg} : Set TwoGrp)) := by
    have heq : χ ⁻¹' ({TwoGrp.neg} : Set TwoGrp) =
        (fun z : Q => TwoGrp.sign (χ z)) ⁻¹' Iio (0 : ℝ) := by
      ext z
      rcases TwoGrp.dichotomy (χ z) with hz | hz <;>
        simp [hz, TwoGrp.neg_ne_one.symm]
    rw [heq]
    exact isOpen_Iio.preimage hsign_cont
  by_cases h1 : (1 : TwoGrp) ∈ A <;> by_cases h2 : TwoGrp.neg ∈ A
  · have hA : A = univ := by
      ext a; rcases TwoGrp.dichotomy a with rfl | rfl <;> simp [h1, h2]
    rw [hA]; exact isOpen_univ
  · have hA : A = {1} := by
      ext a; rcases TwoGrp.dichotomy a with rfl | rfl <;> simp [h1, h2, TwoGrp.neg_ne_one]
    rw [hA]; exact hopen_one
  · have hA : A = {TwoGrp.neg} := by
      ext a; rcases TwoGrp.dichotomy a with rfl | rfl <;> simp [h1, h2, TwoGrp.neg_ne_one.symm]
    rw [hA]; exact hopen_neg
  · have hA : A = ∅ := by
      ext a; rcases TwoGrp.dichotomy a with rfl | rfl <;> simp [h1, h2]
    rw [hA]; exact isOpen_empty

/-- **Boolean Pontryagin point separation**: in any compact Hausdorff commutative topological group
`L` of exponent `2`, every `y₀ ≠ 1` is separated from `1` by a continuous `TwoGrp`-character. -/
theorem exists_continuous_char_ne_one {L : Type u} [CommGroup L] [TopologicalSpace L]
    [IsTopologicalGroup L] [CompactSpace L] [T2Space L] (hexp : ∀ x : L, x * x = 1)
    {y₀ : L} (hy₀ : y₀ ≠ 1) :
    ∃ χ : L →* TwoGrp, Continuous χ ∧ χ y₀ ≠ 1 := by
  obtain ⟨N, hN_closed, hy₀N, hsc⟩ := exists_secondCountable_quotient hexp hy₀
  have : IsClosed (N : Set L) := hN_closed
  have : SecondCountableTopology (L ⧸ N) := hsc
  let q : L →* L ⧸ N := QuotientGroup.mk' N
  have hq_exp : ∀ z : L ⧸ N, z * z = 1 := fun z => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N z
    rw [← map_mul, hexp, map_one]
  have hqy₀ : q y₀ ≠ 1 := fun h => hy₀N ((QuotientGroup.eq_one_iff y₀).mp h)
  let _ : MeasurableSpace (L ⧸ N) := borel (L ⧸ N)
  have : BorelSpace (L ⧸ N) := ⟨rfl⟩
  let μ : Measure (L ⧸ N) :=
    Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (L ⧸ N))
  have : IsProbabilityMeasure μ := ⟨by
    simpa [μ, TopologicalSpace.PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (L ⧸ N))))⟩
  obtain ⟨χ, hχ_cont, hχ_ne⟩ := exists_continuous_char_ne_one_secondCountable μ hq_exp hqy₀
  exact ⟨χ.comp q, hχ_cont.comp continuous_quot_mk, hχ_ne⟩

end BooleanPontryagin

/-! ### Section 2: The supremum block-Hamming Boolean group -/

/-- Underlying product group `∏_{n : ℕ} (ℤ/2ℤ)^{n+1}` with its compact Hausdorff product
topology. -/
abbrev ProdBooleanGroup : Type := ∀ n : ℕ, Fin (n + 1) → TwoGrp

/-- Type wrapper equipping `ProdBooleanGroup` with the supremum block-Hamming metric. -/
structure BlockHammingBase : Type where
  /-- Construct an element from its coordinate array. -/
  ofProd ::
  /-- Extract the underlying coordinate array. -/
  toProd : ProdBooleanGroup

namespace BlockHammingBase

@[ext]
lemma ext {x y : BlockHammingBase} (h : ∀ n i, x.toProd n i = y.toProd n i) : x = y := by
  cases x with | ofProd px =>
  cases y with | ofProd py =>
  exact congr_arg ofProd (funext fun n => funext fun i => h n i)

instance : CommGroup BlockHammingBase where
  one := ⟨1⟩
  mul x y := ⟨x.toProd * y.toProd⟩
  inv x := ⟨x.toProd⁻¹⟩
  div x y := ⟨x.toProd / y.toProd⟩
  div_eq_mul_inv x y := ext fun n i => div_eq_mul_inv (x.toProd n i) (y.toProd n i)
  one_mul x := ext fun n i => one_mul (x.toProd n i)
  mul_one x := ext fun n i => mul_one (x.toProd n i)
  mul_assoc x y z := ext fun n i => mul_assoc (x.toProd n i) (y.toProd n i) (z.toProd n i)
  inv_mul_cancel x := ext fun n i => inv_mul_cancel (x.toProd n i)
  mul_comm x y := ext fun n i => mul_comm (x.toProd n i) (y.toProd n i)

@[simp] lemma toProd_one : (1 : BlockHammingBase).toProd = 1 := rfl
@[simp] lemma toProd_mul (x y : BlockHammingBase) : (x * y).toProd = x.toProd * y.toProd := rfl
@[simp] lemma toProd_inv (x : BlockHammingBase) : x⁻¹.toProd = x.toProd⁻¹ := rfl

lemma mul_self (x : BlockHammingBase) : x * x = 1 :=
  ext fun n i => TwoGrp.mul_self (x.toProd n i)

lemma inv_eq_self (x : BlockHammingBase) : x⁻¹ = x :=
  ext fun n i => TwoGrp.inv_eq_self (x.toProd n i)

/-- The canonical bijective homomorphism `(BlockHammingBase, d) →* ProdBooleanGroup`. -/
def toProdHom : BlockHammingBase →* ProdBooleanGroup where
  toFun := toProd
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Number of non-identity coordinates in block `n`. -/
def blockCount (x : BlockHammingBase) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (n + 1) => x.toProd n i ≠ 1).card

/-- Normalized Hamming weight `blockCount x n / (n + 1) ∈ [0, 1]` on block `n`. -/
noncomputable def blockWeight (x : BlockHammingBase) (n : ℕ) : ℝ :=
  (blockCount x n : ℝ) / ((n + 1 : ℕ) : ℝ)

lemma blockWeight_nonneg (x : BlockHammingBase) (n : ℕ) : 0 ≤ blockWeight x n :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma blockWeight_le_one (x : BlockHammingBase) (n : ℕ) : blockWeight x n ≤ 1 := by
  unfold blockWeight blockCount
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)

lemma bddAbove_blockWeight (x : BlockHammingBase) : BddAbove (range (blockWeight x)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact blockWeight_le_one x n⟩

@[simp]
lemma blockWeight_one (n : ℕ) : blockWeight 1 n = 0 := by
  simp [blockWeight, blockCount]

lemma blockWeight_inv (x : BlockHammingBase) (n : ℕ) : blockWeight x⁻¹ n = blockWeight x n := by
  rw [inv_eq_self]

lemma blockWeight_mul_le (x y : BlockHammingBase) (n : ℕ) :
    blockWeight (x * y) n ≤ blockWeight x n + blockWeight y n := by
  unfold blockWeight
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (Finset.univ.filter fun i : Fin (n + 1) => (x * y).toProd n i ≠ 1) ⊆
      (Finset.univ.filter fun i : Fin (n + 1) => x.toProd n i ≠ 1) ∪
        (Finset.univ.filter fun i : Fin (n + 1) => y.toProd n i ≠ 1) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      toProd_mul, Pi.mul_apply] at hi ⊢
    by_cases hx : x.toProd n i = 1
    · right
      intro hy
      exact hi (by rw [hx, hy, mul_one])
    · exact Or.inl hx
  have hcard : blockCount (x * y) n ≤ blockCount x n + blockCount y n :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact_mod_cast hcard

lemma block_eq_one_of_blockWeight_lt {x : BlockHammingBase} {n : ℕ}
    (h : blockWeight x n < 1 / ((n + 1 : ℕ) : ℝ)) (i : Fin (n + 1)) :
    x.toProd n i = 1 := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  unfold blockWeight at h
  rw [div_lt_div_iff_of_pos_right hpos] at h
  have h0 : blockCount x n = 0 := Nat.lt_one_iff.mp (by exact_mod_cast h)
  by_contra hne
  have hmem : i ∈ Finset.univ.filter (fun j : Fin (n + 1) => x.toProd n j ≠ 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
  exact Finset.card_ne_zero.mpr ⟨i, hmem⟩ h0

/-- Supremum block-Hamming norm `⨆ n : ℕ, blockWeight x n ∈ [0, 1]`. -/
noncomputable def supWeight (x : BlockHammingBase) : ℝ :=
  ⨆ n : ℕ, blockWeight x n

lemma blockWeight_le_supWeight (x : BlockHammingBase) (n : ℕ) :
    blockWeight x n ≤ supWeight x :=
  le_ciSup (bddAbove_blockWeight x) n

lemma supWeight_nonneg (x : BlockHammingBase) : 0 ≤ supWeight x :=
  (blockWeight_nonneg x 0).trans (blockWeight_le_supWeight x 0)

@[simp]
lemma supWeight_one : supWeight 1 = 0 := by
  simp [supWeight]

lemma supWeight_inv (x : BlockHammingBase) : supWeight x⁻¹ = supWeight x := by
  rw [inv_eq_self]

lemma supWeight_mul_le (x y : BlockHammingBase) :
    supWeight (x * y) ≤ supWeight x + supWeight y :=
  ciSup_le fun n => (blockWeight_mul_le x y n).trans
    (add_le_add (blockWeight_le_supWeight x n) (blockWeight_le_supWeight y n))

noncomputable instance : MetricSpace BlockHammingBase where
  dist x y := supWeight (x⁻¹ * y)
  dist_self x := by rw [inv_mul_cancel, supWeight_one]
  dist_comm x y := by
    show supWeight (x⁻¹ * y) = supWeight (y⁻¹ * x)
    rw [← supWeight_inv (x⁻¹ * y), mul_inv_rev, inv_inv]
  dist_triangle x y z := by
    show supWeight (x⁻¹ * z) ≤ supWeight (x⁻¹ * y) + supWeight (y⁻¹ * z)
    have hfact : x⁻¹ * z = (x⁻¹ * y) * (y⁻¹ * z) := by simp [mul_assoc]
    rw [hfact]
    exact supWeight_mul_le _ _
  eq_of_dist_eq_zero {x y} h := ext fun n i => by
    have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    have hw : blockWeight (x⁻¹ * y) n < 1 / ((n + 1 : ℕ) : ℝ) :=
      lt_of_le_of_lt ((blockWeight_le_supWeight (x⁻¹ * y) n).trans_eq h) hpos
    exact inv_mul_eq_one.mp (block_eq_one_of_blockWeight_lt hw i)

lemma dist_eq (x y : BlockHammingBase) : dist x y = supWeight (x⁻¹ * y) := rfl

lemma dist_one_right (x : BlockHammingBase) : dist x 1 = supWeight x := by
  rw [dist_eq, mul_one, supWeight_inv]

instance : IsTopologicalGroup BlockHammingBase where
  continuous_mul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x₀, y₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun {p} hp => ?_⟩
    have hx : dist p.1 x₀ < ε / 2 := lt_of_le_of_lt (le_max_left _ _) hp
    have hy : dist p.2 y₀ < ε / 2 := lt_of_le_of_lt (le_max_right _ _) hp
    rw [dist_eq] at hx hy ⊢
    have hfact : (p.1 * p.2)⁻¹ * (x₀ * y₀) = (p.1⁻¹ * x₀) * (p.2⁻¹ * y₀) := by
      simp [mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
    rw [hfact]
    exact lt_of_le_of_lt (supWeight_mul_le _ _) (by linarith)
  continuous_inv := by
    refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun {y} hy => ?_⟩
    simpa only [inv_eq_self] using hy

/-- The identity homomorphism `(BlockHammingBase, d) →* ProdBooleanGroup` is continuous. -/
theorem continuous_toProdHom : Continuous toProdHom := by
  refine continuous_pi fun n => continuous_pi fun i => ?_
  rw [continuous_iff_continuousAt]
  intro x₀
  have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Metric.ball_mem_nhds x₀ hpos] with x hx
  rw [Metric.mem_ball, dist_comm, dist_eq] at hx
  have hw : blockWeight (x₀⁻¹ * x) n < 1 / ((n + 1 : ℕ) : ℝ) :=
    lt_of_le_of_lt (blockWeight_le_supWeight _ n) hx
  exact (inv_mul_eq_one.mp (block_eq_one_of_blockWeight_lt hw i)).symm

/-- `BlockHammingBase` is complete in its group uniformity. -/
theorem isCompleteGroup : IsCompleteGroup BlockHammingBase := by
  intro F hF hcauchy
  have hblock : ∀ n : ℕ, ∃ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, x.toProd n = y.toProd n := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨A, hAF, hA⟩ := hcauchy _ (Metric.ball_mem_nhds (1 : BlockHammingBase) hpos)
    refine ⟨A, hAF, fun x hx y hy => funext fun i => ?_⟩
    have hd : supWeight (x⁻¹ * y) < 1 / ((n + 1 : ℕ) : ℝ) := by
      simpa [Metric.mem_ball, dist_one_right] using hA x hx y hy
    have hw := lt_of_le_of_lt (blockWeight_le_supWeight _ n) hd
    exact inv_mul_eq_one.mp (block_eq_one_of_blockWeight_lt hw i)
  choose A hAF hA_eq using hblock
  have hAne : ∀ n : ℕ, (A n).Nonempty := fun n => hF.nonempty_of_mem (hAF n)
  let a : ℕ → BlockHammingBase := fun n => (hAne n).some
  have ha : ∀ n : ℕ, a n ∈ A n := fun n => (hAne n).some_mem
  let xStar : BlockHammingBase := ⟨fun n => (a n).toProd n⟩
  refine ⟨xStar, Metric.nhds_basis_ball.ge_iff.mpr fun ε hε => ?_⟩
  obtain ⟨B, hBF, hB⟩ := hcauchy _ (Metric.ball_mem_nhds (1 : BlockHammingBase) (half_pos hε))
  refine mem_of_superset hBF fun x hx => ?_
  rw [Metric.mem_ball, dist_eq]
  have hle : supWeight (x⁻¹ * xStar) ≤ ε / 2 := by
    refine ciSup_le fun n => ?_
    obtain ⟨y, hyB, hyA⟩ := hF.nonempty_of_mem (inter_mem hBF (hAF n))
    have hyn : y.toProd n = xStar.toProd n := hA_eq n y hyA (a n) (ha n)
    have hweq : blockWeight (x⁻¹ * xStar) n = blockWeight (x⁻¹ * y) n := by
      simp [blockWeight, blockCount, hyn]
    rw [hweq]
    have hd : supWeight (x⁻¹ * y) < ε / 2 := by
      simpa [Metric.mem_ball, dist_one_right] using hB x hx y hyB
    exact (blockWeight_le_supWeight _ n).trans hd.le
  exact lt_of_le_of_lt hle (half_lt_self hε)

/-- Counting residue classes in `Fin L`: `|{i : Fin L | i % M = r}| ≤ L / M + 1`. -/
private lemma card_mod_eq_le (L M r : ℕ) :
    (Finset.univ.filter fun i : Fin L => i.val % M = r).card ≤ L / M + 1 := by
  let S : Finset (Fin L) := Finset.univ.filter fun i : Fin L => i.val % M = r
  let f : Fin L → Fin (L / M + 1) := fun i =>
    ⟨i.val / M, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩
  have hinj : Set.InjOn f S := by
    intro i hi j hj hij
    have hdiv : i.val / M = j.val / M := congr_arg Fin.val hij
    have hmodi : i.val % M = r := (Finset.mem_filter.mp hi).2
    have hmodj : j.val % M = r := (Finset.mem_filter.mp hj).2
    apply Fin.ext
    rw [← Nat.div_add_mod i.val M, ← Nat.div_add_mod j.val M, hdiv, hmodi, hmodj]
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin (L / M + 1))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = L / M + 1 := by simp

/-- **Modular block-splitting lemma**: for every `ε > 0`, choosing `N` with `1 / (N + 1) < ε / 2`,
every element `x` vanishing on blocks `< N` factors as a product of `N + 1` elements each of
`supWeight < ε`. -/
lemma exists_prod_small_of_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x : BlockHammingBase, (∀ n < N, x.toProd n = 1) →
      ∃ y : Fin (N + 1) → BlockHammingBase,
        (∏ r : Fin (N + 1), y r) = x ∧ ∀ r : Fin (N + 1), supWeight (y r) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨N, fun x hx => ?_⟩
  let M : ℕ := N + 1
  have hM_pos : 0 < M := Nat.succ_pos N
  let y : Fin M → BlockHammingBase := fun r =>
    ⟨fun n i => if i.val % M = r.val then x.toProd n i else 1⟩
  refine ⟨y, ?_, ?_⟩
  · refine ext fun n i => ?_
    have hprod : ∀ s : Finset (Fin M),
        (∏ r ∈ s, y r).toProd n i = ∏ r ∈ s, (y r).toProd n i := by
      intro s
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s has ih =>
        rw [Finset.prod_cons, Finset.prod_cons, toProd_mul]
        exact congr_arg ((y a).toProd n i * ·) ih
    rw [hprod]
    let r₀ : Fin M := ⟨i.val % M, Nat.mod_lt i.val hM_pos⟩
    rw [Finset.prod_eq_single r₀]
    · simp [y, r₀]
    · intro r _ hr
      have hne : i.val % M ≠ r.val := fun h => hr (Fin.ext h.symm)
      simp [y, hne]
    · intro h; exact absurd (Finset.mem_univ r₀) h
  · intro r
    have hpos_N : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hbound : supWeight (y r) ≤ 2 / ((N + 1 : ℕ) : ℝ) := by
      refine ciSup_le fun n => ?_
      by_cases hn : n < N
      · have hxn : x.toProd n = 1 := hx n hn
        have hzero : blockCount (y r) n = 0 := by
          rw [blockCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ hne
          apply hne
          change (if i.val % M = r.val then x.toProd n i else 1) = 1
          rw [hxn, Pi.one_apply, ite_self]
        simp only [blockWeight, hzero, Nat.cast_zero, zero_div]
        positivity
      · have hNn : N ≤ n := le_of_not_gt hn
        have hsub : (Finset.univ.filter fun i : Fin (n + 1) => (y r).toProd n i ≠ 1) ⊆
            (Finset.univ.filter fun i : Fin (n + 1) => i.val % M = r.val) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, y] at hi ⊢
          by_contra hne
          simp [hne] at hi
        have hcard : blockCount (y r) n ≤ (n + 1) / M + 1 :=
          (Finset.card_le_card hsub).trans (card_mod_eq_le (n + 1) M r.val)
        have hdiv_real : (((n + 1) / M : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (M : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hM_pos)]
          exact_mod_cast Nat.div_mul_le_self (n + 1) M
        have hpos_n : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hM_eq : (M : ℝ) = ((N + 1 : ℕ) : ℝ) := rfl
        calc blockWeight (y r) n
            ≤ ((((n + 1) / M : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hcard) hpos_n.le
          _ ≤ (((n + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (by rw [← hM_eq]; linarith) hpos_n.le
          _ = 1 / ((N + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) := by
              field_simp
          _ ≤ 1 / ((N + 1 : ℕ) : ℝ) + 1 / ((N + 1 : ℕ) : ℝ) := by
              have hle_n : ((N + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.succ_le_succ hNn
              exact add_le_add_right (one_div_le_one_div_of_le hpos_N hle_n) _
          _ = 2 / ((N + 1 : ℕ) : ℝ) := by ring
    have hN' : 1 / ((N + 1 : ℕ) : ℝ) < ε / 2 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hN
    have h2 : 2 / ((N + 1 : ℕ) : ℝ) = 2 * (1 / ((N + 1 : ℕ) : ℝ)) := by ring
    linarith

/-- Every continuous character `(BlockHammingBase, d) →* TwoGrp` vanishes on a tail of blocks
and is therefore continuous for the coarse compact product topology. -/
theorem continuous_prod_of_continuous_twoChar (χ : BlockHammingBase →* TwoGrp)
    (hχ : Continuous χ) : Continuous (χ ∘ ofProd) := by
  have hopen : IsOpen (χ ⁻¹' ({1} : Set TwoGrp)) :=
    (isOpen_discrete ({1} : Set TwoGrp)).preimage hχ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 1 (by simp)
  obtain ⟨N, hN⟩ := exists_prod_small_of_tail hε
  have hker : ∀ x : BlockHammingBase, (∀ n < N, x.toProd n = 1) → χ x = 1 := by
    intro x hx
    obtain ⟨y, rfl, hy⟩ := hN x hx
    rw [map_prod]
    refine Finset.prod_eq_one fun r _ => ?_
    have hmem : y r ∈ Metric.ball (1 : BlockHammingBase) ε := by
      rw [Metric.mem_ball, dist_one_right]; exact hy r
    exact mem_singleton_iff.mp (hball hmem)
  rw [continuous_iff_continuousAt]
  intro p₀
  refine tendsto_nhds_of_eventually_eq ?_
  let U : Set ProdBooleanGroup := ⋂ n : Fin N, (fun p : ProdBooleanGroup => p n.1) ⁻¹' {p₀ n.1}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun n => (isOpen_discrete _).preimage (continuous_apply n.1)
  have hp₀U : p₀ ∈ U := mem_iInter.mpr fun _ => rfl
  filter_upwards [hU_open.mem_nhds hp₀U] with p hp
  simp only [Function.comp_apply]
  have h1 : χ ((ofProd p₀)⁻¹ * ofProd p) = 1 := hker _ fun n hn => by
    have hpn : p n = p₀ n := mem_singleton_iff.mp (mem_iInter.mp hp ⟨n, hn⟩)
    ext i
    change (p₀ n i)⁻¹ * p n i = 1
    rw [hpn, inv_mul_cancel]
  rw [map_mul, map_inv] at h1
  exact (inv_mul_eq_one.mp h1).symm

/-- **Automatic product continuity**: every continuous homomorphism from `BlockHammingBase` into
any compact Hausdorff topological group `K : Type v` (in any universe `v`) is continuous for the
compact product topology on `ProdBooleanGroup`. -/
theorem continuous_prod_of_continuous_hom {K : Type v} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    (h : BlockHammingBase →* K) (hh : Continuous h) :
    Continuous (h ∘ ofProd) := by
  let L : Subgroup K := h.range.topologicalClosure
  have hL_closed : IsClosed (L : Set K) := Subgroup.isClosed_topologicalClosure h.range
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL_closed.isCompact
  have h1 : ∀ x : BlockHammingBase, ∀ b : K, b ∈ closure (range h) → h x * b = b * h x := by
    intro x b hb
    have hclosed : IsClosed {z : K | h x * z = z * h x} :=
      isClosed_eq (continuous_const_mul (h x)) (continuous_mul_const (h x))
    refine hclosed.closure_subset_iff.mpr ?_ hb
    rintro _ ⟨y, rfl⟩
    change h x * h y = h y * h x
    rw [← map_mul, ← map_mul, mul_comm]
  have hL_comm : ∀ a b : L, a * b = b * a := fun a b => Subtype.ext <| by
    have hclosed : IsClosed {z : K | z * b.1 = b.1 * z} :=
      isClosed_eq (continuous_mul_const b.1) (continuous_const_mul b.1)
    refine hclosed.closure_subset_iff.mpr ?_ a.2
    rintro _ ⟨x, rfl⟩
    exact h1 x b.1 b.2
  let _ : CommGroup L := { (inferInstance : Group L) with mul_comm := hL_comm }
  have hL_exp : ∀ a : L, a * a = 1 := fun a => Subtype.ext <| by
    change a.1 * a.1 = 1
    have hclosed : IsClosed {z : K | z * z = 1} :=
      isClosed_eq (continuous_id.mul continuous_id) continuous_const
    refine hclosed.closure_subset_iff.mpr ?_ a.2
    rintro _ ⟨x, rfl⟩
    change h x * h x = 1
    rw [← map_mul, mul_self, map_one]
  let hL : BlockHammingBase →* L :=
    { toFun := fun x => ⟨h x, subset_closure (mem_range_self x)⟩
      map_one' := Subtype.ext (map_one h)
      map_mul' := fun x y => Subtype.ext (map_mul h x y) }
  have hhL : Continuous hL := hh.subtype_mk _
  let Chars : Type v := {χ : L →* TwoGrp // Continuous χ}
  let Φ : L → (Chars → TwoGrp) := fun a χ => χ.1 a
  have hΦ_cont : Continuous Φ := continuous_pi fun χ => χ.2
  have hΦ_inj : Injective Φ := by
    intro a b hab
    by_contra hne
    have hne1 : a⁻¹ * b ≠ 1 := fun heq => hne (inv_mul_eq_one.mp heq)
    obtain ⟨χ, hχ_cont, hχ_ne⟩ := exists_continuous_char_ne_one hL_exp hne1
    have heq : χ a = χ b := congr_fun hab ⟨χ, hχ_cont⟩
    apply hχ_ne
    rw [map_mul, map_inv, heq, inv_mul_cancel]
  have hΦ_emb : Topology.IsEmbedding Φ := (hΦ_cont.isClosedEmbedding hΦ_inj).isEmbedding
  have hcomp_cont : Continuous (Φ ∘ hL ∘ ofProd) :=
    continuous_pi fun χ =>
      continuous_prod_of_continuous_twoChar (χ.1.comp hL) (χ.2.comp hhL)
  exact continuous_subtype_val.comp (hΦ_emb.continuous_iff.mpr hcomp_cont)

/-- Every continuous homomorphism from `BlockHammingBase` into any compact Hausdorff topological
group `K : Type v` (in any universe `v`) has compact image. -/
theorem isCompact_range_of_continuous_hom {K : Type v} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    (h : BlockHammingBase →* K) (hh : Continuous h) :
    IsCompact (range h) := by
  have heq : range h = range (h ∘ ofProd) := by
    ext z
    exact ⟨fun ⟨x, hx⟩ => ⟨x.toProd, hx⟩, fun ⟨p, hp⟩ => ⟨ofProd p, hp⟩⟩
  rw [heq]
  exact isCompact_range (continuous_prod_of_continuous_hom h hh)

/-- `BlockHammingBase` is not compact: the full-block indicators form a `1`-separated sequence. -/
theorem not_compactSpace : ¬ CompactSpace BlockHammingBase := by
  intro hcomp
  let e : ℕ → BlockHammingBase := fun m => ⟨fun n _ => if n = m then TwoGrp.neg else 1⟩
  have hdist : ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → (1 : ℝ) ≤ dist (e m₁) (e m₂) := by
    intro m₁ m₂ hne
    rw [dist_eq]
    refine le_trans ?_ (blockWeight_le_supWeight ((e m₁)⁻¹ * e m₂) m₁)
    have hfilt : (Finset.univ.filter fun i : Fin (m₁ + 1) =>
        ((e m₁)⁻¹ * e m₂).toProd m₁ i ≠ 1) = Finset.univ := by
      refine Finset.filter_eq_self.mpr fun i _ => ?_
      change ((if m₁ = m₁ then TwoGrp.neg else 1)⁻¹ *
        (if m₁ = m₂ then TwoGrp.neg else 1)) ≠ 1
      rw [if_pos rfl, if_neg hne, TwoGrp.inv_eq_self, mul_one]
      exact TwoGrp.neg_ne_one
    unfold blockWeight blockCount
    rw [hfilt, Finset.card_univ, Fintype.card_fin,
      div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m₁))]
  obtain ⟨_, _, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (fun m => mem_univ (e m))
  obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq 1 zero_lt_one
  have hlt : dist (e (φ k)) (e (φ (k + 1))) < 1 :=
    hk k (le_refl k) (k + 1) (Nat.le_succ k)
  have hge : (1 : ℝ) ≤ dist (e (φ k)) (e (φ (k + 1))) :=
    hdist (φ k) (φ (k + 1)) (hφ_mono (Nat.lt_succ_self k)).ne
  linarith

/-- `BlockHammingBase` is nowhere separable: every open ball `Metric.ball 1 r` (`0 < r`) contains a
continuum-indexed uniformly discrete subset, explaining how `BlockHammingBase` evades Banakh's
local K-analyticity obstruction without any non-constructive Choice pathology. -/
theorem not_isSeparable_ball {r : ℝ} (hr : 0 < r) :
    ¬ TopologicalSpace.IsSeparable (Metric.ball (1 : BlockHammingBase) r) := by
  let δ : ℝ := min r 1 / 2
  have hm_pos : 0 < min r 1 := lt_min hr zero_lt_one
  have hδ_pos : 0 < δ := half_pos hm_pos
  have hδ_lt_r : δ < r := lt_of_lt_of_le (half_lt_self hm_pos) (min_le_left r 1)
  have hδ_le_half : δ ≤ 1 / 2 := by
    have hm1 : min r 1 ≤ 1 := min_le_right r 1
    change min r 1 / 2 ≤ 1 / 2
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  let k : ℕ → ℕ := fun n => Nat.floor (δ * ((n + 1 : ℕ) : ℝ))
  have hk_wt_le : ∀ n : ℕ, (k n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ δ := fun n => by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n))]
    exact Nat.floor_le (by positivity)
  have hk_wt_ge : ∀ n : ℕ, N ≤ n → δ / 2 ≤ (k n : ℝ) / ((n + 1 : ℕ) : ℝ) := fun n hn => by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n))]
    have hgt : δ * ((n + 1 : ℕ) : ℝ) - 1 < (k n : ℝ) := Nat.sub_one_lt_floor _
    have hNn : 2 / δ < ((n + 1 : ℕ) : ℝ) := by
      have hle : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn.trans (Nat.le_succ n)
      linarith
    rw [div_lt_iff₀ hδ_pos] at hNn
    linarith
  let fam : (ℕ → Bool) → BlockHammingBase := fun s =>
    ⟨fun n i => if N ≤ n ∧ s (n - N) = true ∧ i.val < k n then TwoGrp.neg else 1⟩
  have hfam_mem : ∀ s : ℕ → Bool, fam s ∈ Metric.ball (1 : BlockHammingBase) r := by
    intro s
    rw [Metric.mem_ball, dist_one_right]
    refine lt_of_le_of_lt (ciSup_le fun n => ?_) hδ_lt_r
    have hsub : (Finset.univ.filter fun i : Fin (n + 1) => (fam s).toProd n i ≠ 1) ⊆
        (Finset.univ.filter fun i : Fin (n + 1) => i.val < k n) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fam] at hi ⊢
      by_contra hle
      simp [hle] at hi
    have hcard : blockCount (fam s) n ≤ k n := by
      refine (Finset.card_le_card hsub).trans ?_
      by_cases hk0 : k n = 0
      · simp [hk0]
      · let proj : Fin (n + 1) → Fin (k n) := fun i =>
          ⟨i.val % k n, Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)⟩
        have hinj : Set.InjOn proj (Finset.univ.filter fun i : Fin (n + 1) => i.val < k n) := by
          intro i hi j hj hij
          have hi' : i.val < k n := (Finset.mem_filter.mp hi).2
          have hj' : j.val < k n := (Finset.mem_filter.mp hj).2
          have heq : i.val % k n = j.val % k n := congr_arg Fin.val hij
          rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at heq
          exact Fin.ext heq
        calc (Finset.univ.filter fun i : Fin (n + 1) => i.val < k n).card
            ≤ (Finset.univ : Finset (Fin (k n))).card :=
              (Finset.card_image_of_injOn hinj).symm.trans_le
                (Finset.card_le_card (Finset.subset_univ _))
          _ = k n := by simp
    calc blockWeight (fam s) n
        ≤ (k n : ℝ) / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
      _ ≤ δ := hk_wt_le n
  have hfam_sep : ∀ s₁ s₂ : ℕ → Bool, s₁ ≠ s₂ → δ / 2 ≤ dist (fam s₁) (fam s₂) := by
    intro s₁ s₂ hne
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hne
    let n : ℕ := N + m
    have hNn : N ≤ n := Nat.le_add_right N m
    have hkn_le : k n ≤ n + 1 := by
      have h1 : (k n : ℝ) ≤ δ * ((n + 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
      have h2 : (k n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        nlinarith [hδ_le_half, (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
      exact_mod_cast h2
    have hdiff : ∀ i : Fin (n + 1), i.val < k n → ((fam s₁)⁻¹ * fam s₂).toProd n i ≠ 1 := by
      intro i hi
      change ((if N ≤ n ∧ s₁ (n - N) = true ∧ i.val < k n then TwoGrp.neg else 1)⁻¹ *
        (if N ≤ n ∧ s₂ (n - N) = true ∧ i.val < k n then TwoGrp.neg else 1)) ≠ 1
      have hsub_eq : n - N = m := Nat.add_sub_cancel_left N m
      rw [hsub_eq, TwoGrp.inv_eq_self]
      cases hs₁ : s₁ m <;> cases hs₂ : s₂ m
      · exact absurd (hs₁.trans hs₂.symm) hm
      · simp [hNn, hi, TwoGrp.neg_ne_one]
      · simp [hNn, hi, TwoGrp.neg_ne_one]
      · exact absurd (hs₁.trans hs₂.symm) hm
    have hcard_ge : k n ≤ blockCount ((fam s₁)⁻¹ * fam s₂) n := by
      let emb : Fin (k n) ↪ Fin (n + 1) :=
        ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hkn_le⟩,
          fun a b h => Fin.ext (by simpa using congr_arg Fin.val h)⟩
      have hsub : Finset.univ.map emb ⊆ Finset.univ.filter
          (fun i : Fin (n + 1) => ((fam s₁)⁻¹ * fam s₂).toProd n i ≠ 1) := by
        intro i hi
        simp only [Finset.mem_map, Finset.mem_univ, true_and] at hi
        obtain ⟨j, rfl⟩ := hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff _ j.isLt⟩
      simpa only [blockCount, Finset.card_map, Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card hsub
    rw [dist_eq]
    calc δ / 2 ≤ (k n : ℝ) / ((n + 1 : ℕ) : ℝ) := hk_wt_ge n hNn
      _ ≤ blockWeight ((fam s₁)⁻¹ * fam s₂) n :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard_ge) (Nat.cast_nonneg _)
      _ ≤ supWeight ((fam s₁)⁻¹ * fam s₂) := blockWeight_le_supWeight _ n
  rintro ⟨D, hD_count, hD_sub⟩
  have hnear : ∀ s : ℕ → Bool, ∃ d : D, dist (fam s) d.1 < δ / 4 := fun s => by
    obtain ⟨d, hdD, hd⟩ :=
      Metric.mem_closure_iff.mp (hD_sub (hfam_mem s)) (δ / 4) (by linarith)
    exact ⟨⟨d, hdD⟩, hd⟩
  choose pick hpick using hnear
  have hpick_inj : Injective pick := by
    intro s₁ s₂ heq
    by_contra hne
    have hsep := hfam_sep s₁ s₂ hne
    have h1 := hpick s₁
    have h2 := hpick s₂
    rw [heq] at h1
    have htri : dist (fam s₁) (fam s₂) ≤ dist (fam s₁) (pick s₂).1 + dist (fam s₂) (pick s₂).1 :=
      (dist_triangle (fam s₁) (pick s₂).1 (fam s₂)).trans_eq (by rw [dist_comm (pick s₂).1])
    linarith
  have : Countable D := hD_count.to_subtype
  have : Countable (ℕ → Bool) := hpick_inj.countable
  obtain ⟨enum, henum⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨m, hm⟩ := henum fun n => !(enum n n)
  have hbit : enum m m = !(enum m m) := congr_fun hm m
  cases hb : enum m m <;> simp [hb] at hbit

/-- **Character compatibility (sharpness of local quasi-convexity in CMPT 1999)**: a `Circle`-valued
character on `ProdBooleanGroup` is continuous for the complete block-Hamming metric if and only if
it is continuous for the compact product topology. -/
theorem continuous_circle_char_iff (χ : BlockHammingBase →* Circle) :
    Continuous χ ↔ Continuous (χ ∘ ofProd) :=
  ⟨fun h => continuous_prod_of_continuous_hom χ h,
    fun h => by
      have hc : Continuous fun x : BlockHammingBase => χ (ofProd x.toProd) :=
        h.comp continuous_toProdHom
      exact hc⟩

/-- The closed separable vanishing-weight subgroup `G_van = {x | blockWeight x n → 0}`. -/
def vanishingSubgroup : Subgroup BlockHammingBase where
  carrier := {x | Tendsto (blockWeight x) atTop (nhds 0)}
  one_mem' := by
    change Tendsto (blockWeight 1) atTop (nhds 0)
    have h0 : blockWeight 1 = fun _ : ℕ => (0 : ℝ) := funext blockWeight_one
    rw [h0]
    exact tendsto_const_nhds
  mul_mem' {x y} hx hy := squeeze_zero (blockWeight_nonneg (x * y)) (blockWeight_mul_le x y)
    (by simpa using hx.add hy)
  inv_mem' {x} hx := by rwa [inv_eq_self]

/-- `vanishingSubgroup` is closed in `BlockHammingBase`. -/
theorem isClosed_vanishingSubgroup : IsClosed (vanishingSubgroup : Set BlockHammingBase) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  change ¬ Tendsto (blockWeight x) atTop (nhds 0) at hx
  rw [Metric.tendsto_atTop] at hx
  have hex : ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ε ≤ blockWeight x n := by
    by_contra hall
    apply hx
    intro ε hε
    by_contra hnoN
    exact hall ⟨ε, hε, fun N => by_contra fun hnon => hnoN ⟨N, fun n hn => by
      have hlt : blockWeight x n < ε := lt_of_not_ge fun hge => hnon ⟨n, hn, hge⟩
      simpa [Real.dist_eq, abs_of_nonneg (blockWeight_nonneg x n)] using hlt⟩⟩
  obtain ⟨ε, hε, hfreq⟩ := hex
  refine ⟨ε / 2, half_pos hε, fun y hy hvan => ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq] at hy
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hvan (ε / 2) (half_pos hε)
  obtain ⟨n, hn, hxn⟩ := hfreq N
  have hyn : blockWeight y n < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (blockWeight_nonneg y n)] using hN n hn
  have hdiff : blockWeight (x⁻¹ * y) n < ε / 2 :=
    lt_of_le_of_lt (blockWeight_le_supWeight _ n) hy
  have htri : blockWeight x n ≤ blockWeight y n + blockWeight (x⁻¹ * y) n := by
    have hfact : x = y * (x⁻¹ * y) := by
      rw [inv_eq_self, mul_comm x y, ← mul_assoc, mul_self, one_mul]
    nth_rewrite 1 [hfact]
    exact blockWeight_mul_le y (x⁻¹ * y) n
  linarith

/-- The quotient `BlockHammingBase ⧸ vanishingSubgroup` is path-connected (hence connected): every
coset `q = [x]` is joined to `1` by the continuous prefix-slicing path
`t ↦ [fun n i => if (i : ℝ) < t * (n + 1) then x n i else 1]` for `t ∈ [0, 1]`. -/
theorem vanishingQuotient_connectedSpace :
    ConnectedSpace (BlockHammingBase ⧸ vanishingSubgroup) := by
  let qMap : BlockHammingBase →* BlockHammingBase ⧸ vanishingSubgroup :=
    QuotientGroup.mk' vanishingSubgroup
  exact @ConnectedSpace.mk _ _ ⟨isPreconnected_of_forall_pair fun q₁ _ q₂ _ => by
  have hjoin : ∀ q : BlockHammingBase ⧸ vanishingSubgroup,
      ∃ S : Set (BlockHammingBase ⧸ vanishingSubgroup),
        IsPreconnected S ∧ (1 : BlockHammingBase ⧸ vanishingSubgroup) ∈ S ∧ q ∈ S := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective vanishingSubgroup q
    let raw : ℝ → BlockHammingBase := fun t =>
      ⟨fun n i => if (i.val : ℝ) < t * ((n + 1 : ℕ) : ℝ) then x.toProd n i else 1⟩
    let γ : ℝ → BlockHammingBase ⧸ vanishingSubgroup := fun t => qMap (raw t)
    have hγ_cont : Continuous γ := by
      rw [continuous_iff_continuousAt]
      intro t₀
      rw [ContinuousAt]
      refine tendsto_def.mpr fun W hW => ?_
      have hpre : qMap ⁻¹' W ∈ nhds (raw t₀) := continuous_quot_mk.continuousAt hW
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
      have hN' : 1 / ((N + 1 : ℕ) : ℝ) < ε / 2 := by
        simpa only [Nat.cast_add, Nat.cast_one] using hN
      let δ : ℝ := ε / 2 - 1 / ((N + 1 : ℕ) : ℝ)
      have hδ : 0 < δ := sub_pos.mpr hN'
      filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
      have htd : |t - t₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      let mod : BlockHammingBase :=
        ⟨fun n i => if n < N then (raw t₀).toProd n i else (raw t).toProd n i⟩
      have hvan : (raw t)⁻¹ * mod ∈ vanishingSubgroup := by
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hnot : ¬ n < N := not_lt.mpr hn
        have hzero : blockCount ((raw t)⁻¹ * mod) n = 0 := by
          rw [blockCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ hne
          apply hne
          change ((raw t).toProd n i)⁻¹ *
            (if n < N then (raw t₀).toProd n i else (raw t).toProd n i) = 1
          rw [if_neg hnot, inv_mul_cancel]
        simp [blockWeight, hzero]
      have hqeq : γ t = qMap mod := by
        change (raw t : BlockHammingBase ⧸ vanishingSubgroup) =
          (mod : BlockHammingBase ⧸ vanishingSubgroup)
        exact QuotientGroup.eq.mpr hvan
      have hmod_ball : mod ∈ Metric.ball (raw t₀) ε := by
        rw [Metric.mem_ball, dist_comm, dist_eq]
        have hsup : supWeight ((raw t₀)⁻¹ * mod) ≤ ε / 2 := by
          refine ciSup_le fun n => ?_
          by_cases hn : n < N
          · have hzero : blockCount ((raw t₀)⁻¹ * mod) n = 0 := by
              rw [blockCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i _ hne
              apply hne
              change ((raw t₀).toProd n i)⁻¹ *
                (if n < N then (raw t₀).toProd n i else (raw t).toProd n i) = 1
              rw [if_pos hn, inv_mul_cancel]
            simp only [blockWeight, hzero, Nat.cast_zero, zero_div]
            exact (half_pos hε).le
          · have hNn : N ≤ n := le_of_not_gt hn
            let lo : ℝ := min t t₀ * ((n + 1 : ℕ) : ℝ)
            let hi : ℝ := max t t₀ * ((n + 1 : ℕ) : ℝ)
            have hpos_n : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
            have hwidth : hi - lo < δ * ((n + 1 : ℕ) : ℝ) := by
              have hsub_m : max t t₀ - min t t₀ = |t - t₀| := by
                rcases le_total t t₀ with hle | hle
                · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
                  ring
                · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
              change max t t₀ * _ - min t t₀ * _ < _
              rw [← sub_mul, hsub_m]
              exact mul_lt_mul_of_pos_right htd hpos_n
            let A : Finset (Fin (n + 1)) :=
              Finset.univ.filter fun i : Fin (n + 1) => ((raw t₀)⁻¹ * mod).toProd n i ≠ 1
            have hA_bounds : ∀ i ∈ A, lo ≤ (i.val : ℝ) ∧ (i.val : ℝ) < hi := by
              intro i hiA
              have hne : ((raw t₀).toProd n i)⁻¹ * (raw t).toProd n i ≠ 1 := by
                have h := (Finset.mem_filter.mp hiA).2
                change ((raw t₀).toProd n i)⁻¹ *
                  (if n < N then (raw t₀).toProd n i else (raw t).toProd n i) ≠ 1 at h
                rwa [if_neg hn] at h
              have hdiff_if : ((i.val : ℝ) < t₀ * ((n + 1 : ℕ) : ℝ)) ≠
                  ((i.val : ℝ) < t * ((n + 1 : ℕ) : ℝ)) := by
                intro hiff
                apply hne
                change (if (i.val : ℝ) < t₀ * ((n + 1 : ℕ) : ℝ) then x.toProd n i else 1)⁻¹ *
                  (if (i.val : ℝ) < t * ((n + 1 : ℕ) : ℝ) then x.toProd n i else 1) = 1
                by_cases hc : (i.val : ℝ) < t₀ * ((n + 1 : ℕ) : ℝ)
                · have hc' : (i.val : ℝ) < t * ((n + 1 : ℕ) : ℝ) := hiff ▸ hc
                  rw [if_pos hc, if_pos hc', inv_mul_cancel]
                · have hc' : ¬ (i.val : ℝ) < t * ((n + 1 : ℕ) : ℝ) := hiff ▸ hc
                  rw [if_neg hc, if_neg hc', inv_one, one_mul]
              rcases le_total t t₀ with hle | hle
              · have hmin : lo = t * ((n + 1 : ℕ) : ℝ) := by simp [lo, min_eq_left hle]
                have hmax : hi = t₀ * ((n + 1 : ℕ) : ℝ) := by simp [hi, max_eq_right hle]
                rw [hmin, hmax]
                by_cases hc : (i.val : ℝ) < t * ((n + 1 : ℕ) : ℝ)
                · have hc0 : (i.val : ℝ) < t₀ * ((n + 1 : ℕ) : ℝ) :=
                    lt_of_lt_of_le hc (mul_le_mul_of_nonneg_right hle hpos_n.le)
                  exact absurd (propext ⟨fun _ => hc, fun _ => hc0⟩) hdiff_if
                · refine ⟨le_of_not_gt hc, by_contra fun hc0 => hdiff_if (propext
                    ⟨fun h => absurd h hc0, fun h => absurd h hc⟩)⟩
              · have hmin : lo = t₀ * ((n + 1 : ℕ) : ℝ) := by simp [lo, min_eq_right hle]
                have hmax : hi = t * ((n + 1 : ℕ) : ℝ) := by simp [hi, max_eq_left hle]
                rw [hmin, hmax]
                by_cases hc0 : (i.val : ℝ) < t₀ * ((n + 1 : ℕ) : ℝ)
                · have hc : (i.val : ℝ) < t * ((n + 1 : ℕ) : ℝ) :=
                    lt_of_lt_of_le hc0 (mul_le_mul_of_nonneg_right hle hpos_n.le)
                  exact absurd (propext ⟨fun _ => hc, fun _ => hc0⟩) hdiff_if
                · refine ⟨le_of_not_gt hc0, by_contra fun hc => hdiff_if (propext
                    ⟨fun h => absurd h hc0, fun h => absurd h hc⟩)⟩
            have hcard_real : (A.card : ℝ) ≤ δ * ((n + 1 : ℕ) : ℝ) + 1 := by
              by_cases hAne : A.Nonempty
              · let imin : Fin (n + 1) := A.min' hAne
                let L : ℕ := Nat.floor (δ * ((n + 1 : ℕ) : ℝ)) + 1
                have hgap : ∀ i ∈ A, i.val - imin.val < L := fun i hiA => by
                  have hle_i : imin.val ≤ i.val := A.min'_le i hiA
                  have hr : ((i.val - imin.val : ℕ) : ℝ) < δ * ((n + 1 : ℕ) : ℝ) := by
                    rw [Nat.cast_sub hle_i]
                    linarith [(hA_bounds i hiA).2, (hA_bounds imin (A.min'_mem hAne)).1, hwidth]
                  exact Nat.lt_succ_of_le (Nat.le_floor hr.le)
                let sh : Fin (n + 1) → Fin L := fun i =>
                  if h : i.val - imin.val < L then ⟨i.val - imin.val, h⟩
                  else ⟨0, Nat.succ_pos _⟩
                have hinj : Set.InjOn sh A := fun i hiA j hjA hij => by
                  have h1 : (sh i).val = i.val - imin.val := by simp [sh, hgap i hiA]
                  have h2 : (sh j).val = j.val - imin.val := by simp [sh, hgap j hjA]
                  have hsub_eq : i.val - imin.val = j.val - imin.val := by
                    rw [← h1, ← h2, hij]
                  have hle1 : imin.val ≤ i.val := A.min'_le i hiA
                  have hle2 : imin.val ≤ j.val := A.min'_le j hjA
                  exact Fin.ext (by omega)
                have hcle : A.card ≤ L :=
                  (Finset.card_image_of_injOn hinj).symm.trans_le
                    ((Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp))
                have hL_le : (L : ℝ) ≤ δ * ((n + 1 : ℕ) : ℝ) + 1 := by
                  have hfl : ((Nat.floor (δ * ((n + 1 : ℕ) : ℝ)) : ℕ) : ℝ) ≤
                      δ * ((n + 1 : ℕ) : ℝ) :=
                    Nat.floor_le (mul_nonneg hδ.le hpos_n.le)
                  have hcast : (L : ℝ) = ((Nat.floor (δ * ((n + 1 : ℕ) : ℝ)) : ℕ) : ℝ) + 1 :=
                    Nat.cast_succ _
                  rw [hcast]
                  exact add_le_add_left hfl 1
                exact (show (A.card : ℝ) ≤ (L : ℝ) by exact_mod_cast hcle).trans hL_le
              · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, Finset.card_empty, Nat.cast_zero]
                positivity
            have hpos_N : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
            have hle_n : ((N + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_le_succ hNn
            calc blockWeight ((raw t₀)⁻¹ * mod) n
                ≤ (δ * ((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_right hcard_real hpos_n.le
              _ = δ + 1 / ((n + 1 : ℕ) : ℝ) := by field_simp
              _ ≤ δ + 1 / ((N + 1 : ℕ) : ℝ) :=
                  add_le_add_right (one_div_le_one_div_of_le hpos_N hle_n) δ
              _ = ε / 2 := sub_add_cancel _ _
        exact lt_of_le_of_lt hsup (half_lt_self hε)
      change γ t ∈ W
      rw [hqeq]
      exact hball hmod_ball
    have hγ0 : γ 0 = 1 := by
      have hr0 : raw 0 = 1 := ext fun n i => by
        change (if (i.val : ℝ) < 0 * ((n + 1 : ℕ) : ℝ) then x.toProd n i else 1) = 1
        rw [zero_mul, if_neg (not_lt.mpr (Nat.cast_nonneg i.val))]
      simp [γ, hr0]
    have hγ1 : γ 1 = qMap x := by
      have hr1 : raw 1 = x := ext fun n i => by
        change (if (i.val : ℝ) < 1 * ((n + 1 : ℕ) : ℝ) then x.toProd n i else 1) = x.toProd n i
        rw [one_mul, if_pos (by exact_mod_cast i.isLt)]
      simp [γ, hr1]
    refine ⟨γ '' Icc 0 1, isPreconnected_Icc.image γ hγ_cont.continuousOn,
      ⟨0, left_mem_Icc.mpr zero_le_one, hγ0⟩, ⟨1, right_mem_Icc.mpr zero_le_one, hγ1⟩⟩
  obtain ⟨S₁, hS₁, h1₁, hq₁⟩ := hjoin q₁
  obtain ⟨S₂, hS₂, h1₂, hq₂⟩ := hjoin q₂
  exact ⟨S₁ ∪ S₂, subset_univ _, Or.inl hq₁, Or.inr hq₂, hS₁.union' ⟨1, h1₁, h1₂⟩ hS₂⟩⟩ ⟨1⟩

/-- The quotient `BlockHammingBase ⧸ vanishingSubgroup` is minimally almost periodic: every
continuous homomorphism from it into any compact Hausdorff topological group `K : Type v` is
trivial. -/
theorem vanishingQuotient_minAP {K : Type v} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    (f : (BlockHammingBase ⧸ vanishingSubgroup) →* K) (hf : Continuous f) :
    ∀ q : BlockHammingBase ⧸ vanishingSubgroup, f q = 1 := by
  let qMap : BlockHammingBase →* BlockHammingBase ⧸ vanishingSubgroup :=
    QuotientGroup.mk' vanishingSubgroup
  let h : BlockHammingBase →* K := f.comp qMap
  have hh_prod : Continuous (h ∘ ofProd) :=
    continuous_prod_of_continuous_hom h (hf.comp continuous_quot_mk)
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective vanishingSubgroup q
  let trunc : ℕ → ProdBooleanGroup := fun N n i => if n < N then x.toProd n i else 1
  have htrunc_lim : Tendsto trunc atTop (nhds x.toProd) :=
    tendsto_pi_nhds.mpr fun n => tendsto_nhds_of_eventually_eq <| by
      filter_upwards [eventually_gt_atTop n] with N hN
      exact funext fun i => if_pos hN
  have htrunc_van : ∀ N : ℕ, ofProd (trunc N) ∈ vanishingSubgroup := fun N => by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnot : ¬ n < N := not_lt.mpr hn
    have hzero : blockCount (ofProd (trunc N)) n = 0 := by
      rw [blockCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hne
      exact hne (if_neg hnot)
    simp [blockWeight, hzero]
  have htrunc_one : ∀ N : ℕ, (h ∘ ofProd) (trunc N) = 1 := fun N => by
    have hq1 : qMap (ofProd (trunc N)) = 1 :=
      (QuotientGroup.eq_one_iff (ofProd (trunc N))).mpr (htrunc_van N)
    change f (qMap (ofProd (trunc N))) = 1
    rw [hq1, map_one]
  have hlim1 : Tendsto ((h ∘ ofProd) ∘ trunc) atTop (nhds (h x)) :=
    (hh_prod.tendsto x.toProd).comp htrunc_lim
  have hlim2 : Tendsto ((h ∘ ofProd) ∘ trunc) atTop (nhds 1) := by
    have heq : ((h ∘ ofProd) ∘ trunc) = fun _ : ℕ => (1 : K) := funext htrunc_one
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim1 hlim2

end BlockHammingBase

/-! ### Section 3: Universe-polymorphic lifting and main disproof -/

/-- Universe-lifted supremum block-Hamming group in `Type u`. -/
abbrev BlockHammingGroup : Type u := ULift.{u} BlockHammingBase

instance : CommGroup BlockHammingGroup.{u} where
  one := ULift.up 1
  mul x y := ULift.up (x.down * y.down)
  inv x := ULift.up x.down⁻¹
  div x y := ULift.up (x.down / y.down)
  div_eq_mul_inv x y := congr_arg ULift.up (div_eq_mul_inv x.down y.down)
  one_mul x := congr_arg ULift.up (one_mul x.down)
  mul_one x := congr_arg ULift.up (mul_one x.down)
  mul_assoc x y z := congr_arg ULift.up (mul_assoc x.down y.down z.down)
  inv_mul_cancel x := congr_arg ULift.up (inv_mul_cancel x.down)
  mul_comm x y := congr_arg ULift.up (mul_comm x.down y.down)

noncomputable instance : MetricSpace BlockHammingGroup.{u} :=
  MetricSpace.induced ULift.down ULift.down_injective inferInstance

/-- Homeomorphism between `BlockHammingGroup.{u}` and `BlockHammingBase`. -/
def blockHammingHomeo : BlockHammingGroup.{u} ≃ₜ BlockHammingBase where
  toEquiv := Equiv.ulift
  continuous_toFun := Metric.continuous_iff.mpr fun _ ε hε => ⟨ε, hε, fun {_} h => h⟩
  continuous_invFun := Metric.continuous_iff.mpr fun _ ε hε => ⟨ε, hε, fun {_} h => h⟩

/-- Multiplicative isomorphism between `BlockHammingGroup.{u}` and `BlockHammingBase`. -/
def blockHammingMulEquiv : BlockHammingGroup.{u} ≃* BlockHammingBase where
  toEquiv := Equiv.ulift
  map_mul' _ _ := rfl

instance : IsTopologicalGroup BlockHammingGroup.{u} where
  continuous_mul :=
    blockHammingHomeo.continuous_invFun.comp
      ((blockHammingHomeo.continuous_toFun.comp continuous_fst).mul
        (blockHammingHomeo.continuous_toFun.comp continuous_snd))
  continuous_inv :=
    blockHammingHomeo.continuous_invFun.comp blockHammingHomeo.continuous_toFun.inv

/-- Universe-lifted compact Hausdorff product group in `Type u`. -/
abbrev ProdBooleanGroupU : Type u := ULift.{u} ProdBooleanGroup

instance : CommGroup ProdBooleanGroupU.{u} where
  one := ULift.up 1
  mul x y := ULift.up (x.down * y.down)
  inv x := ULift.up x.down⁻¹
  div x y := ULift.up (x.down / y.down)
  div_eq_mul_inv x y := congr_arg ULift.up (div_eq_mul_inv x.down y.down)
  one_mul x := congr_arg ULift.up (one_mul x.down)
  mul_one x := congr_arg ULift.up (mul_one x.down)
  mul_assoc x y z := congr_arg ULift.up (mul_assoc x.down y.down z.down)
  inv_mul_cancel x := congr_arg ULift.up (inv_mul_cancel x.down)
  mul_comm x y := congr_arg ULift.up (mul_comm x.down y.down)

instance : IsTopologicalGroup ProdBooleanGroupU.{u} where
  continuous_mul :=
    continuous_uliftUp.comp
      ((continuous_uliftDown.comp continuous_fst).mul
        (continuous_uliftDown.comp continuous_snd))
  continuous_inv := continuous_uliftUp.comp continuous_uliftDown.inv

/-- `BlockHammingGroup.{u}` is complete in every universe `Type u`. -/
theorem blockHammingGroup_isComplete :
    IsCompleteGroup BlockHammingGroup.{u} := by
  intro F hF hcauchy
  have hF' : (Filter.map ULift.down F).NeBot := hF.map _
  obtain ⟨x, hx⟩ := BlockHammingBase.isCompleteGroup (Filter.map ULift.down F) hF' fun U hU => by
    have hpre : ULift.down ⁻¹' U ∈ nhds (1 : BlockHammingGroup.{u}) :=
      blockHammingHomeo.continuous_toFun.continuousAt hU
    obtain ⟨A, hAF, hA⟩ := hcauchy _ hpre
    refine ⟨ULift.down '' A, image_mem_map hAF, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact hA a ha b hb
  refine ⟨ULift.up x, fun V hV => ?_⟩
  exact hx (blockHammingHomeo.continuous_invFun.continuousAt hV)

/-- `BlockHammingGroup.{u}` is Bohr-compact in every universe `Type u`. -/
theorem blockHammingGroup_bohrCompact :
    BohrCompact BlockHammingGroup.{u} := by
  refine ⟨?_, ?_⟩
  · let h : BlockHammingGroup.{u} →* ProdBooleanGroupU.{u} :=
      { toFun := fun x => ULift.up (BlockHammingBase.toProdHom x.down)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine ⟨ProdBooleanGroupU.{u}, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, h, ?_, ?_⟩
    · exact continuous_uliftUp.comp
        (BlockHammingBase.continuous_toProdHom.comp blockHammingHomeo.continuous_toFun)
    · intro x y hxy
      exact congr_arg ULift.up (BlockHammingBase.ext fun n i =>
        congr_fun (congr_fun (congr_arg ULift.down hxy) n) i)
  · intro K _ _ _ _ _ h hh
    let h₀ : BlockHammingBase →* K := h.comp blockHammingMulEquiv.symm.toMonoidHom
    have hh₀ : Continuous h₀ := hh.comp blockHammingHomeo.continuous_invFun
    have hrange : range h = range h₀ := by
      ext z
      exact ⟨fun ⟨x, hx⟩ => ⟨x.down, hx⟩, fun ⟨x, hx⟩ => ⟨ULift.up x, hx⟩⟩
    rw [hrange]
    exact BlockHammingBase.isCompact_range_of_continuous_hom h₀ hh₀

/-- `BlockHammingGroup.{u}` is not compact in any universe `Type u`. -/
theorem blockHammingGroup_not_compact : ¬ CompactSpace BlockHammingGroup.{u} := fun _ =>
  BlockHammingBase.not_compactSpace blockHammingHomeo.compactSpace

/-- **Main Theorem (Disproof of MathOverflow 271680)**: In every universe `Type u`, there exists a
complete, Bohr-compact Abelian topological group that is not compact. -/
theorem mathoverflow_271680 :
    ¬ (∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G],
        IsCompleteGroup G → BohrCompact G → CompactSpace G) :=
  fun hall => blockHammingGroup_not_compact.{u}
    (hall BlockHammingGroup.{u} blockHammingGroup_isComplete.{u}
      blockHammingGroup_bohrCompact.{u})

/-- **Metrizable Boolean strengthening**: In every universe `Type u`, there exists a metric
commutative topological group `G : Type u` of exponent `2` that is complete, Bohr-compact (with
compact range for every continuous homomorphism into any compact Hausdorff topological group
`K : Type v` in every universe `v`), and not compact. -/
theorem exists_metrizable_bohrCompact_noncompact :
    ∃ (G : Type u) (_ : CommGroup G) (_ : MetricSpace G),
      IsTopologicalGroup G ∧ (∀ x : G, x * x = 1) ∧
      IsCompleteGroup G ∧ BohrCompact G ∧ ¬ CompactSpace G ∧
      ∀ (K : Type v) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
        [T2Space K] (h : G →* K), Continuous h → IsCompact (Set.range h) := by
  refine ⟨BlockHammingGroup.{u}, inferInstance, inferInstance, inferInstance,
    fun x => congr_arg ULift.up (BlockHammingBase.mul_self x.down),
    blockHammingGroup_isComplete.{u}, blockHammingGroup_bohrCompact.{u},
    blockHammingGroup_not_compact.{u}, ?_⟩
  intro K _ _ _ _ _ h hh
  let h₀ : BlockHammingBase →* K := h.comp blockHammingMulEquiv.symm.toMonoidHom
  have hh₀ : Continuous h₀ := hh.comp blockHammingHomeo.continuous_invFun
  have hrange : range h = range h₀ :=
    Set.ext fun _ => ⟨fun ⟨x, hx⟩ => ⟨x.down, hx⟩, fun ⟨x, hx⟩ => ⟨ULift.up x, hx⟩⟩
  rw [hrange]
  exact BlockHammingBase.isCompact_range_of_continuous_hom h₀ hh₀

end Mathoverflow271680


set_option linter.hashCommand false in
/--
info: 'Mathoverflow271680.mathoverflow_271680' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow271680.mathoverflow_271680

set_option linter.hashCommand false in
/--
info: 'Mathoverflow271680.exists_continuous_char_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow271680.exists_continuous_char_ne_one

set_option linter.hashCommand false in
/--
info: 'Mathoverflow271680.BlockHammingBase.not_isSeparable_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow271680.BlockHammingBase.not_isSeparable_ball

set_option linter.hashCommand false in
/--
info: 'Mathoverflow271680.BlockHammingBase.continuous_circle_char_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow271680.BlockHammingBase.continuous_circle_char_iff

set_option linter.hashCommand false in
/--
info: 'Mathoverflow271680.BlockHammingBase.vanishingQuotient_connectedSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow271680.BlockHammingBase.vanishingQuotient_connectedSpace

set_option linter.hashCommand false in
/--
info: 'Mathoverflow271680.BlockHammingBase.vanishingQuotient_minAP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow271680.BlockHammingBase.vanishingQuotient_minAP

set_option linter.hashCommand false in
/--
info: 'Mathoverflow271680.exists_metrizable_bohrCompact_noncompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow271680.exists_metrizable_bohrCompact_noncompact

end
