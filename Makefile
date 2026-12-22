# make check      run every check and compare its output with the saved one (about 10 seconds); -j is allowed
# make paper      compile the paper with tectonic (optional)
# Every recipe writes to out/ and never changes a saved output. A difference stops make with an error.
PY = python3
NODE = node
SHELL = /bin/sh
G = gadget
P = partitions
CHECKS = gadget1 gadget2 broken chain part1169 part92 part68 numbers
.PHONY: check paper $(CHECKS)
check: $(CHECKS)
	@echo ALL CHECKS PASSED
out:
	mkdir -p out

# --- Theorem 1: the gadgets (two programs, written separately), a test of the first program, the inequalities of Sections 2 and 3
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
