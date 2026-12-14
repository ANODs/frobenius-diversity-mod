CC      ?= cc
CFLAGS  ?= -std=c99 -O3 -Wall -Wextra -Werror -pedantic
LDFLAGS ?= -lm

.PHONY: all test clean

all: libfrobenius_mod.a test_frobenius_mod

frobenius_mod.o: src/frobenius_mod.c include/frobenius_mod.h
	$(CC) $(CFLAGS) -Iinclude -c src/frobenius_mod.c -o frobenius_mod.o

libfrobenius_mod.a: frobenius_mod.o
	ar rcs libfrobenius_mod.a frobenius_mod.o

test_frobenius_mod: libfrobenius_mod.a tests/test_frobenius_mod.c include/frobenius_mod.h
	$(CC) $(CFLAGS) -Iinclude tests/test_frobenius_mod.c libfrobenius_mod.a $(LDFLAGS) -o test_frobenius_mod

test: test_frobenius_mod
	./test_frobenius_mod

clean:
	rm -f frobenius_mod.o libfrobenius_mod.a test_frobenius_mod
