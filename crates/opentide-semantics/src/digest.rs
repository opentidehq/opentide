//! The digests of `hash` (specs/mir.md, "Functions"): MD5 as RFC 1321 has it,
//! SHA-1, SHA-256 and SHA-512 as FIPS 180-4 does.
//!
//! All four pad the bytes to whole blocks and take the blocks in turn: each
//! block changes a state of a few words by so many rounds, and the state after
//! the last block is the digest.
use vstd::prelude::*;

use crate::value::Text;
use crate::words::Algorithm;

verus! {

/// The state of MD5: A, B, C and D.
pub type State4 = (u32, u32, u32, u32);

/// The state of SHA-1: a to e.
pub type State5 = (u32, u32, u32, u32, u32);

/// The state of SHA-256: a to h.
pub type State8 = (u32, u32, u32, u32, u32, u32, u32, u32);

/// The state of SHA-512: a to h.
pub type Wide8 = (u64, u64, u64, u64, u64, u64, u64, u64);

/// "Addition modulo 2^32."
pub open spec fn plus(x: u32, y: u32) -> u32 {
    ((x + y) % 0x1_0000_0000) as u32
}

/// "Addition modulo 2^64."
pub open spec fn plus_wide(x: u64, y: u64) -> u64 {
    ((x + y) % 0x1_0000_0000_0000_0000) as u64
}

/// "The rotate left (circular left shift) operation", by 1 to 31 bits.
pub open spec fn left(x: u32, n: u32) -> u32 {
    (x << n) | (x >> ((32 - n) as u32))
}

/// "The rotate right (circular right shift) operation", by 1 to 31 bits.
pub open spec fn right(x: u32, n: u32) -> u32 {
    (x >> n) | (x << ((32 - n) as u32))
}

/// The same for a word of 64 bits, by 1 to 63.
pub open spec fn right_wide(x: u64, n: u64) -> u64 {
    (x >> n) | (x << ((64 - n) as u64))
}

/// The number four bytes write, the first the highest.
pub open spec fn word(s: Seq<u8>, at: int) -> u32 {
    ((s[at] as u32) << 24u32) | ((s[at + 1] as u32) << 16u32) | ((s[at + 2] as u32) << 8u32) | (s[at
        + 3] as u32)
}

/// The number four bytes write, the first the lowest.
pub open spec fn word_low_first(s: Seq<u8>, at: int) -> u32 {
    (s[at] as u32) | ((s[at + 1] as u32) << 8u32) | ((s[at + 2] as u32) << 16u32) | ((s[at
        + 3] as u32) << 24u32)
}

/// The number eight bytes write, the first the highest.
pub open spec fn wide(s: Seq<u8>, at: int) -> u64 {
    ((word(s, at) as u64) << 32u64) | (word(s, at + 4) as u64)
}

/// The bytes of a word, the highest first.
pub open spec fn bytes(x: u32) -> Seq<u8> {
    seq![
        (x >> 24u32) as u8,
        ((x >> 16u32) & 0xff) as u8,
        ((x >> 8u32) & 0xff) as u8,
        (x & 0xff) as u8,
    ]
}

/// The bytes of a word, the lowest first.
pub open spec fn bytes_low_first(x: u32) -> Seq<u8> {
    bytes(x).reverse()
}

/// The bytes of a word of 64 bits, the highest first.
pub open spec fn bytes_wide(x: u64) -> Seq<u8> {
    bytes((x >> 32u64) as u32) + bytes((x & 0xffff_ffff) as u32)
}

/// The least number of bytes of 0 after the byte 0x80 that leaves `rest` bytes
/// of the last block for the length.
pub open spec fn zeros(len: nat, block: nat, rest: nat) -> nat {
    let over = len % block;
    if over + 1 + rest <= block {
        (block - rest - 1 - over) as nat
    } else {
        (2 * block - rest - 1 - over) as nat
    }
}

/// "Append the bit 1 to the end of the message, followed by k zero bits."
pub open spec fn filled(s: Seq<u8>, block: nat, rest: nat) -> Seq<u8> {
    s.push(0x80) + Seq::new(zeros(s.len(), block, rest), |i: int| 0u8)
}

/// The number of bits, "modulo 2^64".
pub open spec fn bits(s: Seq<u8>) -> u64 {
    ((8 * s.len()) % 0x1_0000_0000_0000_0000) as u64
}

/// "Then append the 64-bit block that is equal to the number l expressed using
/// a binary representation."
pub open spec fn padded_sha(s: Seq<u8>) -> Seq<u8> {
    filled(s, 64, 8) + bytes_wide(bits(s))
}

/// The same for MD5, "low-order word first".
pub open spec fn padded_md5(s: Seq<u8>) -> Seq<u8> {
    filled(s, 64, 8) + bytes_wide(bits(s)).reverse()
}

/// For SHA-512 blocks have 128 bytes and the length 16. The first 8 are 0 for
/// every text that a computer can hold, and 2^61 bytes or more have no digest
/// here that means anything.
pub open spec fn padded_wide(s: Seq<u8>) -> Seq<u8> {
    filled(s, 128, 16) + bytes_wide(0) + bytes_wide(bits(s))
}

/// MD5's table T: the first 32 bits of the fraction of |sin(i)|, i from 1.
#[verifier::opaque]
pub open spec fn sines() -> Seq<u32> {
    seq![
        0xd76a_a478u32,
        0xe8c7_b756u32,
        0x2420_70dbu32,
        0xc1bd_ceeeu32,
        0xf57c_0fafu32,
        0x4787_c62au32,
        0xa830_4613u32,
        0xfd46_9501u32,
        0x6980_98d8u32,
        0x8b44_f7afu32,
        0xffff_5bb1u32,
        0x895c_d7beu32,
        0x6b90_1122u32,
        0xfd98_7193u32,
        0xa679_438eu32,
        0x49b4_0821u32,
        0xf61e_2562u32,
        0xc040_b340u32,
        0x265e_5a51u32,
        0xe9b6_c7aau32,
        0xd62f_105du32,
        0x0244_1453u32,
        0xd8a1_e681u32,
        0xe7d3_fbc8u32,
        0x21e1_cde6u32,
        0xc337_07d6u32,
        0xf4d5_0d87u32,
        0x455a_14edu32,
        0xa9e3_e905u32,
        0xfcef_a3f8u32,
        0x676f_02d9u32,
        0x8d2a_4c8au32,
        0xfffa_3942u32,
        0x8771_f681u32,
        0x6d9d_6122u32,
        0xfde5_380cu32,
        0xa4be_ea44u32,
        0x4bde_cfa9u32,
        0xf6bb_4b60u32,
        0xbebf_bc70u32,
        0x289b_7ec6u32,
        0xeaa1_27fau32,
        0xd4ef_3085u32,
        0x0488_1d05u32,
        0xd9d4_d039u32,
        0xe6db_99e5u32,
        0x1fa2_7cf8u32,
        0xc4ac_5665u32,
        0xf429_2244u32,
        0x432a_ff97u32,
        0xab94_23a7u32,
        0xfc93_a039u32,
        0x655b_59c3u32,
        0x8f0c_cc92u32,
        0xffef_f47du32,
        0x8584_5dd1u32,
        0x6fa8_7e4fu32,
        0xfe2c_e6e0u32,
        0xa301_4314u32,
        0x4e08_11a1u32,
        0xf753_7e82u32,
        0xbd3a_f235u32,
        0x2ad7_d2bbu32,
        0xeb86_d391u32,
    ]
}

/// How far MD5 rotates: four amounts for each of its four rounds.
#[verifier::opaque]
pub open spec fn turns() -> Seq<u32> {
    seq![
        7u32,
        12u32,
        17u32,
        22u32,
        5u32,
        9u32,
        14u32,
        20u32,
        4u32,
        11u32,
        16u32,
        23u32,
        6u32,
        10u32,
        15u32,
        21u32,
    ]
}

/// The word of the block that MD5's step `t` reads.
pub open spec fn read_at(t: int) -> int {
    if t < 16 {
        t
    } else if t < 32 {
        (5 * t + 1) % 16
    } else if t < 48 {
        (3 * t + 5) % 16
    } else {
        (7 * t) % 16
    }
}

/// MD5's functions F, G, H and I.
pub open spec fn mixed_md5(t: nat, x: u32, y: u32, z: u32) -> u32 {
    if t < 16 {
        (x & y) | (!x & z)
    } else if t < 32 {
        (x & z) | (y & !z)
    } else if t < 48 {
        x ^ y ^ z
    } else {
        y ^ (x | !z)
    }
}

/// One step of MD5: "a = b + ((a + F(b,c,d) + X[k] + T[i]) <<< s)", and the
/// four words change places.
#[verifier::opaque]
pub open spec fn step_md5(h: State4, x: u32, t: nat) -> State4 {
    let (a, b, c, d) = h;
    let sum = plus(plus(plus(a, mixed_md5(t, b, c, d)), x), sines()[t as int]);
    (d, plus(b, left(sum, turns()[(t as int / 16) * 4 + t as int % 4])), b, c)
}

/// The state after `t` steps over the block that starts at `at`.
pub open spec fn steps_md5(h: State4, s: Seq<u8>, at: int, t: nat) -> State4
    decreases t,
{
    if t == 0 {
        h
    } else {
        step_md5(
            steps_md5(h, s, at, (t - 1) as nat),
            word_low_first(s, at + 4 * read_at(t - 1)),
            (t - 1) as nat,
        )
    }
}

/// The state after so many blocks.
pub open spec fn blocks_md5(s: Seq<u8>, n: nat) -> State4
    decreases n,
{
    if n == 0 {
        (0x6745_2301, 0xefcd_ab89, 0x98ba_dcfe, 0x1032_5476)
    } else {
        let h = blocks_md5(s, (n - 1) as nat);
        let r = steps_md5(h, s, 64 * (n - 1), 64);
        (plus(h.0, r.0), plus(h.1, r.1), plus(h.2, r.2), plus(h.3, r.3))
    }
}

/// MD5's message digest: "A, B, C, D, beginning with the low-order byte of A".
pub open spec fn md5(s: Seq<u8>) -> Seq<u8> {
    let p = padded_md5(s);
    let h = blocks_md5(p, p.len() / 64);
    bytes_low_first(h.0) + bytes_low_first(h.1) + bytes_low_first(h.2) + bytes_low_first(h.3)
}

/// SHA-1's message schedule: the word `W_t` of the block that starts at `at`.
#[verifier::opaque]
pub open spec fn scheduled_sha1(s: Seq<u8>, at: int, t: int) -> u32
    decreases t,
{
    if t < 16 {
        word(s, at + 4 * t)
    } else {
        left(
            scheduled_sha1(s, at, t - 3) ^ scheduled_sha1(s, at, t - 8) ^ scheduled_sha1(
                s,
                at,
                t - 14,
            ) ^ scheduled_sha1(s, at, t - 16),
            1,
        )
    }
}

/// SHA-1's functions `f_t` with the constants `K_t`: Ch, Parity, Maj, Parity.
pub open spec fn mixed_sha1(t: nat, x: u32, y: u32, z: u32) -> (u32, u32) {
    if t < 20 {
        ((x & y) ^ (!x & z), 0x5a82_7999)
    } else if t < 40 {
        (x ^ y ^ z, 0x6ed9_eba1)
    } else if t < 60 {
        ((x & y) ^ (x & z) ^ (y & z), 0x8f1b_bcdc)
    } else {
        (x ^ y ^ z, 0xca62_c1d6)
    }
}

/// One step of SHA-1.
#[verifier::opaque]
pub open spec fn step_sha1(v: State5, w: u32, t: nat) -> State5 {
    let (a, b, c, d, e) = v;
    let (f, k) = mixed_sha1(t, b, c, d);
    (plus(plus(plus(plus(left(a, 5), f), e), k), w), a, left(b, 30), c, d)
}

/// The state after `t` steps over a block.
pub open spec fn steps_sha1(v: State5, s: Seq<u8>, at: int, t: nat) -> State5
    decreases t,
{
    if t == 0 {
        v
    } else {
        step_sha1(
            steps_sha1(v, s, at, (t - 1) as nat),
            scheduled_sha1(s, at, t - 1),
            (t - 1) as nat,
        )
    }
}

/// The hash value after so many blocks.
pub open spec fn blocks_sha1(s: Seq<u8>, n: nat) -> State5
    decreases n,
{
    if n == 0 {
        (0x6745_2301, 0xefcd_ab89, 0x98ba_dcfe, 0x1032_5476, 0xc3d2_e1f0)
    } else {
        let h = blocks_sha1(s, (n - 1) as nat);
        let v = steps_sha1(h, s, 64 * (n - 1), 80);
        (plus(h.0, v.0), plus(h.1, v.1), plus(h.2, v.2), plus(h.3, v.3), plus(h.4, v.4))
    }
}

/// SHA-1's message digest.
pub open spec fn sha1(s: Seq<u8>) -> Seq<u8> {
    let p = padded_sha(s);
    let h = blocks_sha1(p, p.len() / 64);
    bytes(h.0) + bytes(h.1) + bytes(h.2) + bytes(h.3) + bytes(h.4)
}

/// SHA-256's constants: "the first 32 bits of the fractional parts of the
/// cube roots of the first 64 prime numbers".
#[verifier::opaque]
pub open spec fn cubes_sha256() -> Seq<u32> {
    seq![
        0x428a_2f98u32,
        0x7137_4491u32,
        0xb5c0_fbcfu32,
        0xe9b5_dba5u32,
        0x3956_c25bu32,
        0x59f1_11f1u32,
        0x923f_82a4u32,
        0xab1c_5ed5u32,
        0xd807_aa98u32,
        0x1283_5b01u32,
        0x2431_85beu32,
        0x550c_7dc3u32,
        0x72be_5d74u32,
        0x80de_b1feu32,
        0x9bdc_06a7u32,
        0xc19b_f174u32,
        0xe49b_69c1u32,
        0xefbe_4786u32,
        0x0fc1_9dc6u32,
        0x240c_a1ccu32,
        0x2de9_2c6fu32,
        0x4a74_84aau32,
        0x5cb0_a9dcu32,
        0x76f9_88dau32,
        0x983e_5152u32,
        0xa831_c66du32,
        0xb003_27c8u32,
        0xbf59_7fc7u32,
        0xc6e0_0bf3u32,
        0xd5a7_9147u32,
        0x06ca_6351u32,
        0x1429_2967u32,
        0x27b7_0a85u32,
        0x2e1b_2138u32,
        0x4d2c_6dfcu32,
        0x5338_0d13u32,
        0x650a_7354u32,
        0x766a_0abbu32,
        0x81c2_c92eu32,
        0x9272_2c85u32,
        0xa2bf_e8a1u32,
        0xa81a_664bu32,
        0xc24b_8b70u32,
        0xc76c_51a3u32,
        0xd192_e819u32,
        0xd699_0624u32,
        0xf40e_3585u32,
        0x106a_a070u32,
        0x19a4_c116u32,
        0x1e37_6c08u32,
        0x2748_774cu32,
        0x34b0_bcb5u32,
        0x391c_0cb3u32,
        0x4ed8_aa4au32,
        0x5b9c_ca4fu32,
        0x682e_6ff3u32,
        0x748f_82eeu32,
        0x78a5_636fu32,
        0x84c8_7814u32,
        0x8cc7_0208u32,
        0x90be_fffau32,
        0xa450_6cebu32,
        0xbef9_a3f7u32,
        0xc671_78f2u32,
    ]
}

/// SHA-256's message schedule.
#[verifier::opaque]
pub open spec fn scheduled_sha256(s: Seq<u8>, at: int, t: int) -> u32
    decreases t,
{
    if t < 16 {
        word(s, at + 4 * t)
    } else {
        let x = scheduled_sha256(s, at, t - 2);
        let y = scheduled_sha256(s, at, t - 15);
        let one = right(x, 17) ^ right(x, 19) ^ (x >> 10u32);
        let zero = right(y, 7) ^ right(y, 18) ^ (y >> 3u32);
        plus(plus(plus(one, scheduled_sha256(s, at, t - 7)), zero), scheduled_sha256(s, at, t - 16))
    }
}

/// One step of SHA-256.
#[verifier::opaque]
pub open spec fn step_sha256(v: State8, w: u32, k: u32) -> State8 {
    let (a, b, c, d, e, f, g, h) = v;
    let one = right(e, 6) ^ right(e, 11) ^ right(e, 25);
    let ch = (e & f) ^ (!e & g);
    let t1 = plus(plus(plus(plus(h, one), ch), k), w);
    let zero = right(a, 2) ^ right(a, 13) ^ right(a, 22);
    let maj = (a & b) ^ (a & c) ^ (b & c);
    (plus(t1, plus(zero, maj)), a, b, c, plus(d, t1), e, f, g)
}

/// The state after `t` steps over a block.
pub open spec fn steps_sha256(v: State8, s: Seq<u8>, at: int, t: nat) -> State8
    decreases t,
{
    if t == 0 {
        v
    } else {
        step_sha256(
            steps_sha256(v, s, at, (t - 1) as nat),
            scheduled_sha256(s, at, t - 1),
            cubes_sha256()[t - 1],
        )
    }
}

/// The hash value after so many blocks.
pub open spec fn blocks_sha256(s: Seq<u8>, n: nat) -> State8
    decreases n,
{
    if n == 0 {
        (
            0x6a09_e667,
            0xbb67_ae85,
            0x3c6e_f372,
            0xa54f_f53a,
            0x510e_527f,
            0x9b05_688c,
            0x1f83_d9ab,
            0x5be0_cd19,
        )
    } else {
        let h = blocks_sha256(s, (n - 1) as nat);
        let v = steps_sha256(h, s, 64 * (n - 1), 64);
        (
            plus(h.0, v.0),
            plus(h.1, v.1),
            plus(h.2, v.2),
            plus(h.3, v.3),
            plus(h.4, v.4),
            plus(h.5, v.5),
            plus(h.6, v.6),
            plus(h.7, v.7),
        )
    }
}

/// SHA-256's message digest.
pub open spec fn sha256(s: Seq<u8>) -> Seq<u8> {
    let p = padded_sha(s);
    let h = blocks_sha256(p, p.len() / 64);
    bytes(h.0) + bytes(h.1) + bytes(h.2) + bytes(h.3) + bytes(h.4) + bytes(h.5) + bytes(h.6)
        + bytes(h.7)
}

/// SHA-512's constants: "the first 64 bits of the fractional parts of the
/// cube roots of the first 80 prime numbers".
#[verifier::opaque]
pub open spec fn cubes_sha512() -> Seq<u64> {
    seq![
        0x428a_2f98_d728_ae22u64,
        0x7137_4491_23ef_65cdu64,
        0xb5c0_fbcf_ec4d_3b2fu64,
        0xe9b5_dba5_8189_dbbcu64,
        0x3956_c25b_f348_b538u64,
        0x59f1_11f1_b605_d019u64,
        0x923f_82a4_af19_4f9bu64,
        0xab1c_5ed5_da6d_8118u64,
        0xd807_aa98_a303_0242u64,
        0x1283_5b01_4570_6fbeu64,
        0x2431_85be_4ee4_b28cu64,
        0x550c_7dc3_d5ff_b4e2u64,
        0x72be_5d74_f27b_896fu64,
        0x80de_b1fe_3b16_96b1u64,
        0x9bdc_06a7_25c7_1235u64,
        0xc19b_f174_cf69_2694u64,
        0xe49b_69c1_9ef1_4ad2u64,
        0xefbe_4786_384f_25e3u64,
        0x0fc1_9dc6_8b8c_d5b5u64,
        0x240c_a1cc_77ac_9c65u64,
        0x2de9_2c6f_592b_0275u64,
        0x4a74_84aa_6ea6_e483u64,
        0x5cb0_a9dc_bd41_fbd4u64,
        0x76f9_88da_8311_53b5u64,
        0x983e_5152_ee66_dfabu64,
        0xa831_c66d_2db4_3210u64,
        0xb003_27c8_98fb_213fu64,
        0xbf59_7fc7_beef_0ee4u64,
        0xc6e0_0bf3_3da8_8fc2u64,
        0xd5a7_9147_930a_a725u64,
        0x06ca_6351_e003_826fu64,
        0x1429_2967_0a0e_6e70u64,
        0x27b7_0a85_46d2_2ffcu64,
        0x2e1b_2138_5c26_c926u64,
        0x4d2c_6dfc_5ac4_2aedu64,
        0x5338_0d13_9d95_b3dfu64,
        0x650a_7354_8baf_63deu64,
        0x766a_0abb_3c77_b2a8u64,
        0x81c2_c92e_47ed_aee6u64,
        0x9272_2c85_1482_353bu64,
        0xa2bf_e8a1_4cf1_0364u64,
        0xa81a_664b_bc42_3001u64,
        0xc24b_8b70_d0f8_9791u64,
        0xc76c_51a3_0654_be30u64,
        0xd192_e819_d6ef_5218u64,
        0xd699_0624_5565_a910u64,
        0xf40e_3585_5771_202au64,
        0x106a_a070_32bb_d1b8u64,
        0x19a4_c116_b8d2_d0c8u64,
        0x1e37_6c08_5141_ab53u64,
        0x2748_774c_df8e_eb99u64,
        0x34b0_bcb5_e19b_48a8u64,
        0x391c_0cb3_c5c9_5a63u64,
        0x4ed8_aa4a_e341_8acbu64,
        0x5b9c_ca4f_7763_e373u64,
        0x682e_6ff3_d6b2_b8a3u64,
        0x748f_82ee_5def_b2fcu64,
        0x78a5_636f_4317_2f60u64,
        0x84c8_7814_a1f0_ab72u64,
        0x8cc7_0208_1a64_39ecu64,
        0x90be_fffa_2363_1e28u64,
        0xa450_6ceb_de82_bde9u64,
        0xbef9_a3f7_b2c6_7915u64,
        0xc671_78f2_e372_532bu64,
        0xca27_3ece_ea26_619cu64,
        0xd186_b8c7_21c0_c207u64,
        0xeada_7dd6_cde0_eb1eu64,
        0xf57d_4f7f_ee6e_d178u64,
        0x06f0_67aa_7217_6fbau64,
        0x0a63_7dc5_a2c8_98a6u64,
        0x113f_9804_bef9_0daeu64,
        0x1b71_0b35_131c_471bu64,
        0x28db_77f5_2304_7d84u64,
        0x32ca_ab7b_40c7_2493u64,
        0x3c9e_be0a_15c9_bebcu64,
        0x431d_67c4_9c10_0d4cu64,
        0x4cc5_d4be_cb3e_42b6u64,
        0x597f_299c_fc65_7e2au64,
        0x5fcb_6fab_3ad6_faecu64,
        0x6c44_198c_4a47_5817u64,
    ]
}

/// SHA-512's message schedule.
#[verifier::opaque]
pub open spec fn scheduled_sha512(s: Seq<u8>, at: int, t: int) -> u64
    decreases t,
{
    if t < 16 {
        wide(s, at + 8 * t)
    } else {
        let x = scheduled_sha512(s, at, t - 2);
        let y = scheduled_sha512(s, at, t - 15);
        let one = right_wide(x, 19) ^ right_wide(x, 61) ^ (x >> 6u64);
        let zero = right_wide(y, 1) ^ right_wide(y, 8) ^ (y >> 7u64);
        plus_wide(
            plus_wide(plus_wide(one, scheduled_sha512(s, at, t - 7)), zero),
            scheduled_sha512(s, at, t - 16),
        )
    }
}

/// One step of SHA-512.
#[verifier::opaque]
pub open spec fn step_sha512(v: Wide8, w: u64, k: u64) -> Wide8 {
    let (a, b, c, d, e, f, g, h) = v;
    let one = right_wide(e, 14) ^ right_wide(e, 18) ^ right_wide(e, 41);
    let ch = (e & f) ^ (!e & g);
    let t1 = plus_wide(plus_wide(plus_wide(plus_wide(h, one), ch), k), w);
    let zero = right_wide(a, 28) ^ right_wide(a, 34) ^ right_wide(a, 39);
    let maj = (a & b) ^ (a & c) ^ (b & c);
    (plus_wide(t1, plus_wide(zero, maj)), a, b, c, plus_wide(d, t1), e, f, g)
}

/// The state after `t` steps over a block.
pub open spec fn steps_sha512(v: Wide8, s: Seq<u8>, at: int, t: nat) -> Wide8
    decreases t,
{
    if t == 0 {
        v
    } else {
        step_sha512(
            steps_sha512(v, s, at, (t - 1) as nat),
            scheduled_sha512(s, at, t - 1),
            cubes_sha512()[t - 1],
        )
    }
}

/// The hash value after so many blocks.
pub open spec fn blocks_sha512(s: Seq<u8>, n: nat) -> Wide8
    decreases n,
{
    if n == 0 {
        (
            0x6a09_e667_f3bc_c908,
            0xbb67_ae85_84ca_a73b,
            0x3c6e_f372_fe94_f82b,
            0xa54f_f53a_5f1d_36f1,
            0x510e_527f_ade6_82d1,
            0x9b05_688c_2b3e_6c1f,
            0x1f83_d9ab_fb41_bd6b,
            0x5be0_cd19_137e_2179,
        )
    } else {
        let h = blocks_sha512(s, (n - 1) as nat);
        let v = steps_sha512(h, s, 128 * (n - 1), 80);
        (
            plus_wide(h.0, v.0),
            plus_wide(h.1, v.1),
            plus_wide(h.2, v.2),
            plus_wide(h.3, v.3),
            plus_wide(h.4, v.4),
            plus_wide(h.5, v.5),
            plus_wide(h.6, v.6),
            plus_wide(h.7, v.7),
        )
    }
}

/// SHA-512's message digest.
pub open spec fn sha512(s: Seq<u8>) -> Seq<u8> {
    let p = padded_wide(s);
    let h = blocks_sha512(p, p.len() / 128);
    bytes_wide(h.0) + bytes_wide(h.1) + bytes_wide(h.2) + bytes_wide(h.3) + bytes_wide(h.4)
        + bytes_wide(h.5) + bytes_wide(h.6) + bytes_wide(h.7)
}

/// Bytes "in lower-case hexadecimal", two digits each.
pub open spec fn hexadecimal(s: Seq<u8>) -> Text {
    Seq::new(
        2 * s.len(),
        |i: int|
            crate::json::hex(
                if i % 2 == 0 {
                    s[i / 2] as int / 16
                } else {
                    s[i / 2] as int % 16
                },
            ),
    )
}

/// "The digest of a text's UTF-8 bytes, in lower-case hexadecimal."
#[verifier::opaque]
pub open spec fn hash(algorithm: Algorithm, s: Text) -> Text {
    let s = vstd::utf8::encode_utf8(s);
    hexadecimal(
        match algorithm {
            Algorithm::Md5 => md5(s),
            Algorithm::Sha1 => sha1(s),
            Algorithm::Sha256 => sha256(s),
            Algorithm::Sha512 => sha512(s),
        },
    )
}

} // verus!
