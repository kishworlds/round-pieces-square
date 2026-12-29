# make check      run every check and compare its output with the saved one (about 30 seconds); -j is allowed
# make paper      compile the paper with tectonic (optional)
# make lean-data  compare the data files of the Lean project with the certificates (Python only; part of make check)
# make lean       lean-data, then build the Lean project, compare the list of axioms with the saved one and search for sorry.
#                 Not part of make check. Needs elan and first downloads the compiled Mathlib (several GB); see lean/README.md.
#                 make lean CACHE=true skips the download, if Mathlib is already there. The build uses one process for each
#                 processor; with little memory use  LEAN_NUM_THREADS=1 make lean
# Every recipe writes to out/ and never changes a saved output. A difference stops make with an error.
PY = python3
NODE = node
CACHE = lake exe cache get
SHELL = /bin/sh
G = gadget
P = partitions
CHECKS = gadget1 gadget2 broken chain part1169 part92 part68 numbers lean-data
.PHONY: check paper lean $(CHECKS)
check: $(CHECKS)
	@echo ALL CHECKS PASSED
out:
	mkdir -p out

# --- Theorem 1: the gadgets (two programs, written separately), a test of both, the inequalities of Sections 2, 3 and 7
gadget1: | out
	$(PY) $(G)/check_gadget.py > out/check_gadget.txt
	cmp out/check_gadget.txt $(G)/results/check_gadget.txt
gadget2: | out
	$(PY) $(G)/check_gadget_second.py > out/check_gadget_second.txt
	cmp out/check_gadget_second.txt $(G)/results/check_gadget_second.txt
broken: | out
	$(PY) $(G)/test_broken.py > out/test_broken.txt
	cmp out/test_broken.txt $(G)/results/test_broken.txt
chain: | out
	$(PY) $(G)/check_chain.py > out/check_chain.txt
	cmp out/check_chain.txt $(G)/results/check_chain.txt

# --- Theorem 2: the partitions, two programs each
part1169 part92 part68: part%: | out
	$(PY) $(P)/check_first.py $(P)/cert_$*.json > out/first_$*.txt
	cmp out/first_$*.txt $(P)/results/first_$*.txt
	$(NODE) $(P)/check_second.js $(P)/cert_$*.json > out/second_$*.txt
	cmp out/second_$*.txt $(P)/results/second_$*.txt

# --- the numbers and tables of the paper against the saved outputs and the certificate
numbers:
	$(PY) numbers_check.py

paper:
	cd paper && tectonic optimal-aspect-ratio-square.tex

lean-data:
	$(PY) lean/gen/mk_data.py --check
	$(PY) lean/gen/mk_gadget.py --check > /dev/null
lean: lean-data
	cd lean && $(CACHE)
	cd lean && ./check.sh
