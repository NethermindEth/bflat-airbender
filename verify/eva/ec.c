/*
 * Eva harness of the elliptic-curve accelerators: src/ec.c and its curves, src/bn254.c and src/bls12.c, and
 * src/ecc.c (secp256k1 and secp256r1). Every entry point runs on any bytes, with any hint tape or none, and with
 * up to MaxPairs pairs or items where it takes a count. Eva must report no alarm: no out-of-bounds access, no
 * undefined behaviour, and on Airbender every call of the delegation with the operands and operation its contract
 * asks for (u256.h). Field elements are 256-bit or 384-bit values, so the harness cannot enumerate them: Eva follows
 * every path on abstract values.
 */
#include "../../src/ec.h"
#include "../../src/u256.h"
#include "__fc_builtin.h"

zkvm_status zkvm_bn254_g1_add(const uint8_t p1[64], const uint8_t p2[64], uint8_t result[64]);
zkvm_status zkvm_bn254_g1_mul(const uint8_t point_in[64], const uint8_t scalar[32], uint8_t result[64]);
zkvm_status zkvm_bn254_pairing(const uint8_t *pairs, size_t num_pairs, bool *verified);
zkvm_status zkvm_bls12_g1_add(const uint8_t p1[96], const uint8_t p2[96], uint8_t result[96]);
zkvm_status zkvm_bls12_g2_add(const uint8_t p1[192], const uint8_t p2[192], uint8_t result[192]);
zkvm_status zkvm_bls12_g1_msm(const uint8_t *pairs, size_t num_pairs, uint8_t result[96]);
zkvm_status zkvm_bls12_g2_msm(const uint8_t *pairs, size_t num_pairs, uint8_t result[192]);
zkvm_status zkvm_bls12_pairing(const uint8_t *pairs, size_t num_pairs, bool *verified);
zkvm_status zkvm_bls12_map_fp_to_g1(const uint8_t field_element[48], uint8_t result[96]);
zkvm_status zkvm_bls12_map_fp2_to_g2(const uint8_t field_element[96], uint8_t result[192]);
zkvm_status zkvm_kzg_point_eval(const uint8_t commitment[48], const uint8_t z[32], const uint8_t y[32],
                                const uint8_t proof[48], bool *verified);
zkvm_status zkvm_secp256k1_ecrecover(const uint8_t msg[32], const uint8_t sig[64], uint8_t recid, uint8_t output[64]);
void airbender_secp256k1_ecrecover_batch(const uint8_t *msgs, const uint8_t *sigs, const uint8_t *recids,
                                         uint8_t *outputs, uint8_t *ok, uint32_t count);
int airbender_secp256k1_verify_batch(const uint8_t *msgs, const uint8_t *sigs, const uint8_t *recids,
                                     const uint8_t *keys, const uint8_t *rys, const uint8_t *weights, uint32_t count);
zkvm_status zkvm_secp256r1_verify(const uint8_t msg[32], const uint8_t sig[64], const uint8_t pubkey[64],
                                  bool *verified);

enum
{
    MaxPairs = 5, /* one more than PairingBatch: a whole batch and a partial one */
    TapeDigits = 64, /* a pairing witness, c, 1/c and w: 60 digits on BLS12-381 */
    Bytes = 288 * MaxPairs /* the largest input: BLS12-381 pairs of a G1 and a G2 point */
};

static uint8_t In[Bytes], In2[Bytes], In3[Bytes], Out[Bytes], Ok[MaxPairs];
static u256d Tape[TapeDigits];

static void any(uint8_t *b, unsigned n)
{
    for (unsigned i = 0; i < n; i++)
        b[i] = Frama_C_unsigned_char_interval(0, 255);
}

/* No tape, or a tape of any digits of which the run may find any number left. */
static void any_tape(void)
{
    for (unsigned i = 0; i < TapeDigits; i++)
        for (unsigned j = 0; j < 8; j++)
            Tape[i].w[j] = Frama_C_unsigned_int_interval(0, 0xffffffffu);
    FieldHints.active = Frama_C_unsigned_int_interval(0, 1);
    FieldHints.next = Tape + Frama_C_unsigned_int_interval(0, TapeDigits);
    FieldHints.end = Tape + TapeDigits;
}

static size_t setup(void)
{
    any(In, Bytes);
    any(In2, Bytes);
    any(In3, Bytes);
    any_tape();
    return Frama_C_unsigned_int_interval(0, MaxPairs);
}

/* One analysis per entry point: verify/run_eva.sh runs each as -main. Each makes any number of calls, every one on
   inputs of its own, so that what the entry points keep from one call to the next (the lines of the last G2 points,
   the tables of G, a curve's constants) is in every state earlier calls can leave. Across entry points that state is
   keyed by the curve it belongs to. */
#define CALLS(body) \
    do \
    { \
        body; \
    } while (Frama_C_nondet(0, 1))
static bool Verified;
void eva_bn254_g1_add(void) { CALLS(setup(); zkvm_bn254_g1_add(In, In2, Out)); }
void eva_bn254_g1_mul(void) { CALLS(setup(); zkvm_bn254_g1_mul(In, In2, Out)); }
void eva_bn254_pairing(void) { CALLS(size_t n = setup(); zkvm_bn254_pairing(In, n, &Verified)); }
void eva_bls12_g1_add(void) { CALLS(setup(); zkvm_bls12_g1_add(In, In2, Out)); }
void eva_bls12_g2_add(void) { CALLS(setup(); zkvm_bls12_g2_add(In, In2, Out)); }
void eva_bls12_g1_msm(void) { CALLS(size_t n = setup(); zkvm_bls12_g1_msm(In, n, Out)); }
void eva_bls12_g2_msm(void) { CALLS(size_t n = setup(); zkvm_bls12_g2_msm(In, n, Out)); }
void eva_bls12_pairing(void) { CALLS(size_t n = setup(); zkvm_bls12_pairing(In, n, &Verified)); }
void eva_bls12_map_fp_to_g1(void) { CALLS(setup(); zkvm_bls12_map_fp_to_g1(In, Out)); }
void eva_bls12_map_fp2_to_g2(void) { CALLS(setup(); zkvm_bls12_map_fp2_to_g2(In, Out)); }
void eva_kzg_point_eval(void) { CALLS(setup(); zkvm_kzg_point_eval(In, In2, In2 + 32, In3, &Verified)); }
void eva_secp256k1_ecrecover(void) { CALLS(setup(); zkvm_secp256k1_ecrecover(In, In2, In3[0], Out)); }
void eva_secp256k1_ecrecover_batch(void)
{
    CALLS(size_t n = setup(); airbender_secp256k1_ecrecover_batch(In, In2, In3, Out, Ok, (uint32_t)n));
}
void eva_secp256k1_verify_batch(void)
{
    /* Each count on its own: the window, and with it the size of every table, follows from the count. Up to two
       signatures, eight terms: their up to 272 additions fill a batch of the MSM (MsmBatchSize) and start another,
       and up to 17 terms take the same window and paths; more would only make the analysis longer. */
    do
    {
        size_t n = setup() % 3;
        /*@ split n; */
        airbender_secp256k1_verify_batch(In, In2, In3, In2 + 64 * MaxPairs, In3 + 64, In + 64 * MaxPairs, (uint32_t)n);
    } while (Frama_C_nondet(0, 1));
}
void eva_secp256r1_verify(void) { CALLS(setup(); zkvm_secp256r1_verify(In, In2, In3, &Verified)); }
