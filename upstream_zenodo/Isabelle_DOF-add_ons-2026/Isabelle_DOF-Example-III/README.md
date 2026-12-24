# Isabelle_DOF-Example-III: An Operational Semantics of CSP

A paper written in Isabelle/DOF about an operational semantics of CSP, based on
the AFP entries `HOL-CSP_OpSem` and `HOL-CSP_Proc-Omata`. The text refers to the
formal content of these theories, partly within the context of their locales.

## Building

Install the add-ons as described in the top-level `README.md`
(`isabelle components -u .`), which makes the document engine `dof` available
to this session. Then, in the directory of the add-ons:

```console
foo@bar:Isabelle_DOF-add_ons-2026$ isabelle build -D Isabelle_DOF-Example-III
```

The PDF is generated into the directory `output`.

## Commands Within Locales

The theory `Local_Targets` adds the commands `Theorem_in*` and `Definition_in*`.
They behave like `Theorem*` and `Definition*`, but can also be used within a
`context` block of a locale, or with a target as in `Theorem_in* (in L)`.
