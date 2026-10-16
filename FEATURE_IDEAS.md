# Fixen feature ideas

- Support native Haskell-style character literals in Fixen expressions, such as `'a'`, so `Char` facts do not require embedded-Haskell constants.
- Allow Fixen files with no rule declarations, so fact-only programs can define relations and queries without adding a dummy rule.
- Support multiple conclusion facts from one rule, so a single inference can record related results such as a derived parser node and its structure.
- Support mutually exclusive rule branches, so a specific case such as `Nullable l` can prevent the general fallback rule from firing as well.
- Support demand-driven (lazy) rule evaluation, so `solve` can compute only facts needed by a query instead of always saturating the entire database. This is needed when the global fact lattice has an infinite ascending chain even though a particular finite query requires only a finite prefix.
