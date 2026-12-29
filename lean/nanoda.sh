#!/bin/sh
# Exports the proof of `RoundLean.main`, with everything on which it depends (including Mathlib), and checks it with nanoda, a kernel for
# Lean by another author.  `leanexport` and `nanoda_bin` come with this version of Lean.  Run `lake build` before.
# Usage: ./nanoda.sh   (needs about 0.6 GB of disk space in the temporary directory)
set -eu
cd "$(dirname "$0")"
bin=$(lake env lean --print-prefix)/bin
tmp=$(mktemp -d)
lake env "$bin/leanexport" RoundLean.Main -- RoundLean.main > "$tmp/main.ndjson"
cat > "$tmp/config.json" <<J
{"export_file_path": "$tmp/main.ndjson", "use_stdin": false, "num_threads": 4, "stack_size_bytes": 1073741824,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true, "pp_declars": ["RoundLean.main", "RoundLean.MainStatement"],
 "pp_to_stdout": true, "print_success_message": true}
J
"$bin/nanoda_bin" "$tmp/config.json"
rm -r "$tmp"
