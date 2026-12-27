import OMAReductions.R_shuffle_square_two_cuts_R2

-- Reduction shuffle-square-two-cuts.R2.H2.R1 of step shuffle-square-two-cuts.R2.H2
-- Credit: @iconka1

namespace OMA.R_shuffle_square_two_cuts_R2_H2_R1

/- Following @djinyus (R2, PR #373937), two zero positions have the same
   type when they have the same red and blue prefix counts. Their possible
   partners agree outside the pair. Only whole types need to be deleted:
   a surviving twin lets us restore a deleted vertex without decreasing
   the excess of odd components over deleted vertices. -/

/-- Local graph step. Restoring a twin touches at most one surviving
component, since every neighbor other than the surviving twin is adjacent
to that twin. Thus at most one previously odd component can disappear. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (U : Set V) (i j : V),
    i ∈ U → j ∉ U →
    (∀ v, i ≠ v → j ≠ v → (G.Adj i v ↔ G.Adj j v)) →
    ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤
      ((⊤ : G.Subgraph).deleteVerts (U \ {i})).coe.oddComponents.ncard + 1

/-- Descent using only deletions that are unions of zero types. For 2m
ones this leaves at most 2m+1 types, regardless of the number of zeros. -/
def H2 : Prop :=
  ∀ w : List (Fin 2), (∀ d, Even (w.count d)) →
  let feasible := fun d : ℕ =>
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ σ : Equiv.Perm (Fin 3),
        let v := (List.ofFn fun i => ![a,b,c] (σ i)).flatten
        let O := (Finset.range v.length).filter fun i => v[i]? = some 1
        let Z := (Finset.range v.length).filter fun i => v[i]? = some 0
        ∃ A : Finset ℕ, A ⊆ O ∧ A.card = (O \ A).card ∧
          let R := fun i : ℕ => (A.filter (· < i)).card
          let B := fun i : ℕ => ((O \ A).filter (· < i)).card
          (∀ p : ℕ → ℤ, 0 ≤ ∑ i ∈ Z, max (p (R i)) (-p (B i))) ∧
          let G := SimpleGraph.fromRel (fun i j : ↥Z => R i = B j)
          ∀ U : Set ↥Z,
            (∀ i ∈ U, ∀ j : ↥Z, R i = R j → B i = B j → j ∈ U) →
            ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ U.ncard + d
  ∀ d : ℕ, feasible (d+1) → feasible d

/-- Lift a bound on whole types to every deletion without changing the
word, the cut sites, the coloring, the prices, or the excess budget. -/
lemma liftBound (restore : H1) {V : Type} [Fintype V] (r b : V → ℕ) (d : ℕ)
    (h : ∀ U : Set V, (∀ i ∈ U, ∀ j : V, r i = r j → b i = b j → j ∈ U) →
      ((⊤ : (SimpleGraph.fromRel (fun i j => r i = b j)).Subgraph).deleteVerts U).coe.oddComponents.ncard ≤
        U.ncard + d) :
    ∀ U : Set V,
      ((⊤ : (SimpleGraph.fromRel (fun i j => r i = b j)).Subgraph).deleteVerts U).coe.oddComponents.ncard ≤
        U.ncard + d := by
  classical
  let G := SimpleGraph.fromRel (fun i j => r i = b j)
  suffices aux : ∀ n : ℕ, ∀ U : Set V, U.ncard ≤ n →
      ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ U.ncard + d from
    fun U => aux U.ncard U le_rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro U hn
    by_cases full : ∀ i ∈ U, ∀ j : V, r i = r j → b i = b j → j ∈ U
    · exact h U full
    push Not at full
    obtain ⟨i, hi, j, hr, hb, hj⟩ := full
    have smaller : (U \ {i}).ncard < U.ncard :=
      Set.ncard_lt_ncard (show U \ {i} ⊂ U from
        ⟨fun _ hx => hx.1, fun back => (back hi).2 rfl⟩)
    have twins : ∀ v, i ≠ v → j ≠ v → (G.Adj i v ↔ G.Adj j v) := by
      intro v h₁ h₂
      change (i ≠ v ∧ (r i = b v ∨ r v = b i)) ↔ (j ≠ v ∧ (r j = b v ∨ r v = b j))
      simp only [h₁, h₂, hr, hb]
    have step := restore V G U i j hi hj twins
    have prev := ih _ (lt_of_lt_of_le smaller hn) (U \ {i}) le_rfl
    omega

theorem main : H1 → H2 → OMA.R_shuffle_square_two_cuts_R2.H2 := by
  intro restore descend w he
  intro feasible d hd
  obtain ⟨a,b,c,hw,σ,A,ha,hc,hp,hg⟩ := hd
  obtain ⟨a',b',c',hw',σ',A',ha',hc',hp',hg'⟩ :=
    descend w he d ⟨a,b,c,hw,σ,A,ha,hc,hp,fun U _ => hg U⟩
  refine ⟨a',b',c',hw',σ',A',ha',hc',hp',?_⟩
  let v := (List.ofFn fun i => ![a',b',c'] (σ' i)).flatten
  let O := (Finset.range v.length).filter fun i => v[i]? = some 1
  let Z := (Finset.range v.length).filter fun i => v[i]? = some 0
  exact liftBound restore (fun i : ↥Z => (A'.filter (· < i.val)).card)
    (fun i : ↥Z => ((O \ A').filter (· < i.val)).card) d hg'

end OMA.R_shuffle_square_two_cuts_R2_H2_R1
