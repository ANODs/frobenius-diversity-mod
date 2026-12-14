CC      ?= cc
CFLAGS  ?= -std=c99 -O3 -Wall -Wextra -Werror
PFLAGS  ?= -pthread
LDFLAGS ?= -lm

BINS = search_f16_f32 deep_search_m4_m5 sim_rayleigh sim_papr_rrc sim_llr_fec

.PHONY: all verify clean

all: $(BINS)

search_f16_f32: search_f16_f32.c
	$(CC) $(CFLAGS) $< $(LDFLAGS) -o $@

deep_search_m4_m5: deep_search_m4_m5.c
	$(CC) $(CFLAGS) $(PFLAGS) $< $(LDFLAGS) -o $@

sim_rayleigh: sim_rayleigh.c
	$(CC) $(CFLAGS) $(PFLAGS) $< $(LDFLAGS) -o $@

sim_papr_rrc: sim_papr_rrc.c
	$(CC) $(CFLAGS) $< $(LDFLAGS) -o $@

sim_llr_fec: sim_llr_fec.c
	$(CC) $(CFLAGS) $(PFLAGS) $< $(LDFLAGS) -o $@

verify:
	python3 verify_phase8.py

clean:
	rm -f $(BINS)
