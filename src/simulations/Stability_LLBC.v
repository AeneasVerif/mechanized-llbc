Require Import Relations.
Require Import base PathToSubtree SimulationUtils lang.
Require Import  Symbolic_states LLBC_sharp LLBC_plus LLBC.
From stdpp Require Import list_relations fin_maps.

Local Open Scope llbc_scope.

Variant node_sim : LLBC.nodes -> Symbolic_states.nodes -> Prop :=
  | Sym_NBottom : node_sim nbot%llbc nbot%llbc_plus
  | Sym_NInt n : node_sim (LLBC.NInt n) (Symbolic_states.NInt n)
  | Sym_NBool b : node_sim (LLBC.NBool b) (Symbolic_states.NBool b)
  | Sym_NMutLoan ty l : node_sim (nloan^m(l)) (nloan^m(ty, l))
  | Sym_NMutBorrow l : node_sim (nborrow^m(l))%llbc (nborrow^m(l))%llbc_plus
.

Inductive value_sim : LLBC.value -> Symbolic_states.value -> Prop :=
  | Sym_VBottom : value_sim bot bot
  | Sym_VInt n : value_sim (LLBC.VInt n) (Symbolic_states.VInt n)
  | Sym_VBool b : value_sim (LLBC.VBool b) (Symbolic_states.VBool b)
  | Sym_VMutLoan ty l : value_sim (loan^m(l)) (loan^m(ty, l))
  | Sym_VMutBorrow l v w :
      value_sim v w -> value_sim (borrow^m(l, v))%llbc (borrow^m(l, w))%llbc_plus
.

Section ValueSimilar.
  Hint Constructors node_sim : core.
  Global Program Instance ValueSimilar_LLBC_LLBC_plus : ValueSimilar _ _ _ _ node_sim value_sim.
  Next Obligation.
    intros vl vh. split.
    - induction 1; split; cbn; auto.
    - intros (H & G). destruct vl; destruct vh; inversion H; subst; constructor.
      apply Forall2_cons_1 in G. destruct G as (? & _). assumption.
  Qed.
  Next Obligation. constructor. Qed.
End ValueSimilar.

Definition state_sim := state_similar (value_similar := value_sim).
Definition pair_sim := pair_similar (value_similar := value_sim).

Lemma eval_proj_stable Sl Sh perm proj pi pi' (Hsim : state_sim Sl Sh) :
  LLBC_sharp.eval_proj Sh perm proj pi pi' -> LLBC.eval_proj Sl perm proj pi pi'.
Proof.
  intros [ ].
  - eapply get_node_similar in get_q; [ | exact Hsim].
    destruct get_q as (? & get_q & G). inversion G. subst. econstructor; eauto.
Qed.

Lemma eval_place_stable Sl Sh perm p pi (Hsim : state_sim Sl Sh) :
  (Sh |-{p} p =>^{perm} pi)%llbc_sharp -> (Sl |-{p} p =>^{perm} pi)%llbc.
Proof.
  intros ((vh & get_vh) & H). split.
  - specialize (Hsim (Acc_var (fst (fst p)))). rewrite get_vh in Hsim.
    inversion Hsim; subst. auto.
  - induction H; econstructor; eauto. eapply eval_proj_stable; eassumption.
Qed.

Lemma copy_stable : forward_simulation value_sim value_sim (LLBC_sharp.copy_val) (LLBC.copy_val).
Proof.
  intros ? ?. induction 1.
  - intros ?. inversion 1. subst. execution_step; econstructor.
  - intros ?. inversion 1. subst. execution_step; econstructor.
  - intros ?. inversion 1.
Qed.

Lemma eval_operand_stable op :
  forward_simulation state_sim pair_sim (LLBC_sharp.eval_operand op) (LLBC.eval_operand op).
Proof.
  intros Sh vSh Heval Sl Hsim. destruct Heval.
  - execution_step. { constructor. } split; [constructor | assumption].
  - execution_step. { constructor. } split; [constructor | assumption].
  - eapply eval_place_stable in Heval_place; [ | eassumption]. apply copy_stable in Hcopy_val.
    edestruct Hcopy_val as (? & ? & ?). { apply sget_sim; eassumption. }
    execution_step. { econstructor; eassumption. } split; assumption.
  - eapply eval_place_stable in Heval; [ | eassumption].
    execution_step. { econstructor. eassumption.
      eapply not_value_contains_sim_r; [ | now apply sget_sim | exact move_no_loan].
      intros ? ? G K. destruct K. inversion G. constructor.
      eapply not_value_contains_sim_r; [ | now apply sget_sim | exact move_no_bot].
      intros ? ? G ->. inversion G. reflexivity. }
    split. { now apply sget_sim. } { apply sset_sim; [assumption | constructor]. }
Qed.

Lemma eval_binary_op_stable op u0 u1 v0 v1 w1 :
  LLBC_sharp.eval_binary_op op u1 v1 w1 -> value_sim u0 u1 -> value_sim v0 v1 ->
  exists w0, value_sim w0 w1 /\ LLBC.eval_binary_op op u0 v0 w0.
Proof. destruct 1; inversion 1; inversion 1; subst; eexists; split; constructor. Qed.

Lemma eval_rvalue_stable rv :
  forward_simulation state_sim pair_sim (LLBC_sharp.eval_rvalue rv) (LLBC.eval_rvalue rv).
Proof.
  intros ? ? Heval S Hsim. destruct Heval.
  - apply eval_operand_stable in Heval_op. specialize (Heval_op _ Hsim).
    destruct Heval_op as (? & ? & ?). execution_step; [constructor | ]; eassumption.
  - apply eval_operand_stable in eval_op_0. specialize (eval_op_0 _ Hsim).
    destruct eval_op_0 as ((? & ?) & (? & Hsim') & eval_op_0).
    apply eval_operand_stable in eval_op_1. specialize (eval_op_1 _ Hsim').
    destruct eval_op_1 as ((? & ?) & (? & ?) & eval_op_1).
    eapply eval_binary_op_stable in Hbinop; [ | eassumption..]. destruct Hbinop as (? & ? & ?).
    execution_step. { econstructor; eassumption. } split; assumption.
  - eapply eval_place_stable in eval_p; [ | eassumption].
    execution_step. { econstructor. eassumption.
      eapply not_value_contains_sim_r; [ | now apply sget_sim | exact borrow_no_loan].
      intros ? ? G K. destruct K. inversion G. constructor.
      eapply not_value_contains_sim_r; [ | now apply sget_sim | exact borrow_no_bot].
      intros ? ? G ->. inversion G. reflexivity.
      eapply not_state_contains_sim_r; [ | eassumption..].
      inversion 1; intros [=<-]; reflexivity. }
    split.
    { constructor. apply sget_sim. assumption. }
    { apply sset_sim; [assumption | constructor]. }
Qed.

Lemma store_stable p : forward_simulation pair_sim state_sim (LLBC_sharp.store p) (LLBC.store p).
Proof.
  intros ? ? Hstore (v & S) Hsim. destruct Hstore, Hsim.
  eapply eval_place_stable in eval_p; [ | eassumption].
  execution_step. { constructor. eassumption.
    eapply not_contains_outer_sim_r; [ | | now apply sget_sim | exact no_outer_loan].
    intros ? ? G K. destruct K. inversion G. constructor.
    intros ? ? G K. destruct K. inversion G. constructor.
    eapply fresh_anon_sim_r in H; eassumption. }
  apply add_anon_sim. { now apply sset_sim. } { now apply sget_sim. }
Qed.

Lemma state_similar_abstraction S0 S1 i A : state_sim S0 (S1,,, i |-> A) -> A = empty.
Proof.
  intros Hsim. apply map_empty. intros j. specialize (Hsim (Acc_abstraction i j)).
  rewrite LLBC.get_at_abstraction, Symbolic_states.get_at_abstraction in Hsim.
  cbn in Hsim. simpl_map. inversion Hsim. reflexivity.
Qed.

Lemma state_similar_add_empty_abstraction S0 S1 i :
  fresh_abstraction S1 i -> state_sim S0 (S1,,, i |-> empty) -> state_sim S0 S1.
Proof.
  intros Hfresh Hsim acc. specialize (Hsim acc). destruct acc.
  - rewrite LLBC.get_at_var, Symbolic_states.get_at_var in *. exact Hsim.
  - rewrite LLBC.get_at_anon, Symbolic_states.get_at_anon in *. exact Hsim.
  - rewrite LLBC.get_at_abstraction, Symbolic_states.get_at_abstraction in *.
    cbn in Hsim. rewrite lookup_insert in Hsim. destruct (decide _) as [<- | ].
    + rewrite Hfresh. constructor.
    + exact Hsim.
  - rewrite LLBC.get_at_box_loc, Symbolic_states.get_at_box_loc. constructor.
Qed.

Lemma reorg_stable : forward_simulation state_sim state_sim (LLBC_sharp.reorg) (LLBC.reorg^*).
Proof.
  intros ? ? [? Hreorg] S Hsim. destruct Hreorg.
  - eapply get_node_similar in get_loan; [ | exact Hsim].
    destruct get_loan as (? & get_loan & G). inversion G. rewrite <-H in get_loan. subst.
    eapply get_node_similar in get_borrow; [ | exact Hsim].
    destruct get_borrow as (? & get_borrow & K). inversion K. rewrite <-H in get_borrow. subst.
    execution_step.
    { constructor. eapply Reorg_End_MutBorrow; eauto.
      eapply not_value_contains_sim_r; [ | now apply sget_sim | eassumption].
      intros ? ? GG KK. destruct KK. inversion GG. constructor.
      eapply no_ancestor_sim_r; [ | eassumption..].
      intros ? ? GG KK. destruct KK. inversion GG. constructor. }
    apply sset_sim; [ | constructor]. apply sset_sim; auto. now apply sget_sim.
  - apply state_similar_abstraction, insert_non_empty in Hsim. contradiction.
  - apply state_similar_abstraction in Hsim as ?. subst.
    apply state_similar_add_empty_abstraction in Hsim; [ | assumption].
    apply add_anons_empty in Hadd_anons. subst.
    execution_step. { reflexivity. } assumption.
Qed.

Lemma reorgs_stable : forward_simulation state_sim state_sim (LLBC_sharp.reorg^*) (LLBC.reorg^*).
Proof.
  intros ? ? Hreorg.
  induction Hreorg as [ | ? ? ? IH Hreorg%reorg_stable] using clos_refl_trans_ind_left.
  - intros ? ?. eexists. split; [eassumption | reflexivity].
  - intros ? (? & Hsim & ?)%IH. specialize (Hreorg _ Hsim). destruct Hreorg as (? & ? & ?).
    eexists. split; [eassumption | ]. etransitivity; eassumption.
Qed.

Variant result_sim : option (flow_token * LLBC.state) -> branching_state -> Prop :=
  | Sim_result r S_llbc S_symb :
      state_sim S_llbc S_symb -> result_sim (Some (r, S_llbc)) {[r := S_symb]}
  | Sim_divergence : result_sim None empty
.

Lemma is_join_empty B B' : is_join B empty B' -> B = B'.
Proof.
  intros H. apply map_eq. intros r. specialize (H r).
  unfold branching_state in *. simpl_map. inversion H; reflexivity.
Qed.
Lemma empty_is_join B B' : is_join empty B B' -> B = B'.
Proof.
  intros H. apply map_eq. intros r. specialize (H r).
  unfold branching_state in *. simpl_map. inversion H; reflexivity.
Qed.

(* TODO: move? *)
Lemma end_loop_tag_is_Some r : r <> rUnit -> r <> rContinue -> is_Some (end_loop_tag r).
Proof. intros. destruct r; auto; contradiction. Qed.

Lemma end_loop_singleton_continue B : end_loop {[rContinue := B]} = empty. Proof. reflexivity. Qed.

Lemma eval_stmt_stable n s :
  forward_simulation state_sim result_sim (LLBC_plus.eval_stmt n s) (LLBC.eval_stmt n s).
Proof.
  intros ? ? Heval. induction Heval; intros ? Hsim.
  - execution_step; constructor.
  - execution_step; constructor. assumption.
  - execution_step; constructor. assumption.
  - execution_step; constructor. assumption.
  - execution_step; constructor. assumption.
  - apply IHHeval in Hsim as (? & Hsim & ?). destruct Hsim.
    + apply lookup_singleton_None in Hno_unit.
      execution_step. { apply E_Seq_Propagate; eassumption. } constructor. assumption.
    + execution_step. { apply E_Seq_Interrupt. assumption. } constructor.
  - apply IHHeval1 in Hsim as (? & Hsim & ?).
    destruct Hsim as [? ? ? Hsim | ];
        [ | setoid_rewrite lookup_empty in H_unit; discriminate].
    apply lookup_singleton_Some in H_unit. destruct H_unit as (-> & ->).
    apply IHHeval2 in Hsim as (? & Hsim & ?).
    execution_step. { eapply E_Seq_Unit; eassumption. }
    setoid_rewrite delete_singleton_eq in His_join. apply is_join_empty in His_join.
    congruence.
  - apply eval_rvalue_stable in eval_rv. destruct (eval_rv _ Hsim) as (? & Hsim' & ?).
    apply store_stable in Hstore. specialize (Hstore _ Hsim'). destruct Hstore as (? & ? & ?).
    execution_step. { econstructor; eassumption. } constructor. assumption.
  - apply eval_operand_stable in eval_cond. apply eval_cond in Hsim.
    destruct Hsim as ((? & ?) & (cond_sim & Hsim) & ?). inversion cond_sim; subst.
    apply IHHeval in Hsim as (? & ? & ?).
    execution_step. { eapply E_IfThenElse_T; eassumption. } assumption.
  - apply eval_operand_stable in eval_cond. apply eval_cond in Hsim.
    destruct Hsim as ((? & ?) & (cond_sim & Hsim) & ?). inversion cond_sim; subst.
    apply IHHeval in Hsim as (? & ? & ?).
    execution_step. { eapply E_IfThenElse_F; eassumption. } assumption.
  - apply eval_operand_stable in eval_cond. apply eval_cond in Hsim.
    destruct Hsim as ((? & ?) & (cond_sim & Hsim) & ?). inversion cond_sim.
  - apply reorgs_stable in Hreorg. apply Hreorg in Hsim as (? & Hsim & ?).
    apply IHHeval in Hsim as (? & ? & ?).
    execution_step. { eapply E_Reorg; eassumption. } assumption.
  - apply IHHeval in Hsim as (? & Hsim & ?). destruct Hsim.
    + apply lookup_singleton_None in no_unit, no_continue.
      destruct (end_loop_tag_is_Some r no_unit no_continue) as (r' & Hr').
      execution_step. { eapply E_Loop_Stop; eassumption. }
      setoid_rewrite pkmap_insert; [ | exact partial_inj_end_loop_tag | apply lookup_empty].
      unfold insert_permuted_key. rewrite Hr'. constructor. assumption.
    + execution_step. { apply E_Loop_Interrupt. assumption. } constructor.
  - apply IHHeval1 in Hsim as (? & Hsim & ?).
    destruct Hsim as [? ? ? Hsim | ];
        [ | setoid_rewrite lookup_empty in Hcontinue; discriminate].
    apply lookup_singleton_Some in Hcontinue. destruct Hcontinue as (-> & ->).
    apply IHHeval2 in Hsim as (? & Hsim & ?).
    execution_step. { eapply E_Loop_Continue; eassumption. }
    rewrite end_loop_singleton_continue in His_join. apply empty_is_join in His_join.
    congruence.
Qed.
