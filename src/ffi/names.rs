//! C11 symbol policy. The source lexer has already checked the complete
//! spelling. External symbols share a namespace with the native runtime.

pub(super) fn symbol(name: &str, imported: bool) -> Result<String, String> {
    if name.starts_with('_') || name.contains("__") {
        return Err(format!("reserved spelling for C linkage '{name}'"));
    }
    // C11 guarantees 31 significant initial characters for external names.
    if name.len() > (if imported { 31 } else { 28 }) {
        return Err("C symbol exceeds 31 characters after export prefix".into());
    }
    if !imported {
        return Ok(format!("st_{name}"));
    }
    if reserved(name) {
        return Err(format!("reserved C symbol '{name}', use a named wrapper"));
    }
    Ok(name.into())
}

fn reserved(name: &str) -> bool {
    // Reject implementation names, standard types, thread functions, and
    // families reserved by C11 sections 7.1.3 and 7.31.
    for prefix in [
        "st_", "stl_", "stv_", "ST_", "atomic_", "memory_", "cnd_", "mtx_", "thrd_", "tss_", "INT",
        "UINT", "SIG", "TIME_", "LC_", "FE_", "ATOMIC_",
    ] {
        if name.starts_with(prefix) {
            return true;
        }
    }
    for prefix in ["is", "to", "str", "mem", "wcs"] {
        if name
            .strip_prefix(prefix)
            .and_then(|rest| rest.as_bytes().first())
            .is_some_and(u8::is_ascii_lowercase)
        {
            return true;
        }
    }
    if name.ends_with("_t") {
        return true;
    }
    let math = name.strip_suffix(['f', 'l']).unwrap_or(name);
    if MATH
        .split_ascii_whitespace()
        .any(|f| f == name || f == math)
    {
        return true;
    }
    RESERVED.split_ascii_whitespace().any(|key| key == name)
}

const MATH: &str = "
abs acos acosh asin asinh atan atan2 atanh cbrt ceil copysign cos cosh erf erfc exp exp2 expm1
fabs fdim floor fma fmax fmin fmod frexp hypot ilogb ldexp lgamma llrint llround log log10 log1p
log2 logb lrint lround modf nan nearbyint nextafter nexttoward pow remainder remquo rint round
scalbln scalbn sin sinh sqrt tan tanh tgamma trunc cabs cacos cacosh carg casin casinh catan
catanh ccos ccosh cexp cimag clog conj cpow cproj creal csin csinh csqrt ctan ctanh cerf cerfc
cexp2 cexpm1 clog10 clog1p clog2 clgamma ctgamma
";

const RESERVED: &str = "
auto break case char const continue default do double else enum extern float for goto if inline
int long register restrict return short signed sizeof static struct switch typedef union unsigned
void volatile while asm typeof typeof_unqual constexpr bool false true nullptr static_assert
thread_local alignas alignof main errno exit quick_exit abort system signal raise atexit at_quick_exit
getenv setlocale localeconv setjmp longjmp fegetround fesetround feclearexcept fegetexceptflag
feraiseexcept fesetexceptflag fetestexcept fegetenv feholdexcept fesetenv feupdateenv
imaxabs imaxdiv remove rename tmpfile tmpnam fclose fflush fopen freopen setbuf setvbuf fprintf
fscanf printf scanf snprintf sprintf sscanf vfprintf vfscanf vprintf vscanf vsnprintf vsprintf
vsscanf fgetc fgets fputc fputs getc getchar gets putc putchar puts ungetc fread fwrite fgetpos
fseek fsetpos ftell rewind clearerr feof ferror perror atof atoi atol atoll rand srand aligned_alloc
calloc free malloc realloc bsearch qsort labs llabs div ldiv lldiv mblen mbtowc wctomb mbstowcs
wcstombs clock difftime mktime time timespec_get asctime ctime gmtime localtime call_once mbrtoc16
c16rtomb mbrtoc32 c32rtomb fwprintf fwscanf swprintf swscanf vfwprintf vfwscanf vswprintf
vswscanf vwprintf vwscanf wprintf wscanf fgetwc fgetws fputwc fputws fwide getwc getwchar putwc
putwchar ungetwc wmemchr wmemcmp wmemcpy wmemmove wmemset btowc wctob mbsinit mbrlen mbrtowc
wcrtomb mbsrtowcs wctrans wctype
";
