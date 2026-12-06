import LeanVerify.Transitions
namespace LeanVerify
def wardenx_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= wardenx_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
