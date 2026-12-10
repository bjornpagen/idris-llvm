## idris-size-change-closure

- sites: everything the stock host checks (stage 0 and the libraries); every
  strongly connected component whose calls pass many arguments on, some
  decreased and some whole (the frontend's `Translate/Terms.idr` mutual
  block the costliest)
- workaround: `upstream/172-idris-size-change-closure/idris.patch`: the
  closure keeps, between two functions, only the graphs no other is weaker
  than, and the loop check reads each kept graph's idempotent power
- retire: when the Idris pin carries upstream's fix
