import Mathlib
import EthLib.Execution.Evm
import EthLib.Execution.Transactions.Inclusion
import EthLib.Execution.Transactions.Authorization

namespace EipAccountSpecs

open EthLib.Base
open EthLib.Execution
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

/-- The account has code, and that code is neither empty nor an EIP-7702 delegation
indicator. This is the account-code condition that makes EIP-3607 reject a signed
transaction sender and EIP-7702 reject an authorization authority. -/
def RegularNonemptyCode (state : TransactionState) (account : Address) : Prop :=
  let codeHash := (state.getAccount account).codeHash
  ∃ code : ByteArray,
    state.getCode codeHash = .ok code ∧
    0 < code.size ∧
    isValidDelegation code = false

/-- No ordinarily signed transaction that recovers `account` as its sender passes
EthLib's block-inclusion rules. The omitted `knownSender` argument is therefore
`none`; simulated transactions are intentionally outside the retirement claim. -/
def NoIncludedTransactionFrom (state : TransactionState) (account : Address) : Prop :=
  ∀ (fork : Fork) (chainId : UInt64) (env : BlockEnvironment fork)
      (used : BlockGas) (tx : Transaction) (included : Included),
    checkInclusion chainId env used state tx = .ok included →
      included.sender ≠ account

/-- No EIP-7702 authorization can pass the code-and-nonce acceptance check when
`account` is used as its recovered authority. Signature recovery and chain scope
are earlier checks, so ruling this check out rules out acceptance of the tuple. -/
def NoAcceptedAuthorizationBy (state : TransactionState) (account : Address) : Prop :=
  ∀ auth : Authorization, authorityAccepts state account auth ≠ .ok true

/-- Round-1 statement prepared for the EIP-8298 transition relation supplied by AS.

`CommittedMigration account committed` is to mean that EIP-7702 plus a successful
`SETCODEFROM` transaction committed regular non-empty code at `account`.
`ReachableFuture committed future` is to be instantiated with the legal post-commit
EthLib/EIP-8298 state-transition closure. Keeping these relations explicit prevents
the round-1 artifact from inventing a transition system absent from pinned EthLib.
-/
def ecdsa_retirement_irreversible_statement
    (CommittedMigration : Address → TransactionState → Prop)
    (ReachableFuture : TransactionState → TransactionState → Prop) : Prop :=
  ∀ (account : Address) (committed future : TransactionState),
    CommittedMigration account committed →
    ReachableFuture committed future →
      RegularNonemptyCode future account ∧
      NoIncludedTransactionFrom future account ∧
      NoAcceptedAuthorizationBy future account

#print axioms EipAccountSpecs.ecdsa_retirement_irreversible_statement

end EipAccountSpecs
